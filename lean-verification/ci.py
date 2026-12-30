"""Import and axiom checks for the verified library, run from lean-verification."""
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
import os
import time
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RESULT = re.compile(
    r"'([^']+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
)


def entries():
    names = re.findall(r"^#print axioms (\S+)\s*$",
                       (ROOT / "Audit.lean").read_text(encoding="utf-8"), re.M)
    if not names or len(set(names)) != len(names):
        raise SystemExit("Empty or duplicate axiom audit entries")
    return names


def sources():
    files = [ROOT / "LieCharTwo.lean", *(ROOT / "LieCharTwo").rglob("*.lean")]
    graph = {}
    for path in files:
        name = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        source = path.read_text(encoding="utf-8")
        bad = re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b", source)
        if bad:
            raise SystemExit(f"{path}:{source.count(chr(10), 0, bad.start()) + 1}: {bad[0]}")
        graph[name] = re.findall(r"^\s*import\s+(\S+)", source, re.M)
    seen = set()
    todo = ["LieCharTwo"]
    while todo:
        name = todo.pop()
        if name in seen or name == "Mathlib" or name.startswith("Mathlib."):
            continue
        if name not in graph:
            raise SystemExit(f"Unexpected import from the verified library: {name}")
        seen.add(name)
        todo.extend(graph[name])
    missing = graph.keys() - seen
    if missing:
        raise SystemExit(f"Unreachable modules: {sorted(missing)}")
    order = tuple(TopologicalSorter({
        name: [item for item in imports if item in graph]
        for name, imports in graph.items()
    }).static_order())
    print(f"{len(seen)-1} modules reachable, {len(entries())} audit entries", flush=True)
    return graph, order


def diagnose(graph, order, failed, out):
    """Report likely downstream errors after a failed build, never produce oleans."""
    if len(failed) < 2:
        return
    imports = sorted({dep for name in failed for dep in graph[name] if dep not in failed})
    lines = [f"import {mod}" for mod in imports]
    locations = {}
    for name in order:
        if name not in failed:
            continue
        path = Path(*name.split(".")).with_suffix(".lean")
        source = (ROOT / path).read_text(encoding="utf-8").splitlines()
        for number, line in enumerate(source, 1):
            locations[len(lines) + 1] = (path, number)
            lines.append("" if line.lstrip().startswith("import ") else line)
        lines.append("")
    print("Diagnostic only: blocked sources in one file. The build remains failed.", flush=True)
    file = out / "Blocked.lean"
    file.write_text("\n".join(lines) + "\n", encoding="utf-8")
    try:
        diagnostic = subprocess.run(["lean", "-DmaxErrors=400", str(file)], cwd=ROOT, timeout=300, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = diagnostic.stdout
    except subprocess.TimeoutExpired as exc:
        print("Downstream diagnostic timed out, showing partial output", flush=True)
        output = (exc.stdout or b"").decode(errors="replace")
    # Keep errors and locations. Suppress cascading linter notices in the diagnostic only.
    report = []
    seen = set()
    remaining = 0
    for line in output.splitlines():
        hit = re.match(r".*Blocked\.lean:(\d+):(\d+): (.*)", line)
        if hit:
            remaining = 0
            loc = locations.get(int(hit[1]))
            if loc is not None and hit[3].startswith("error") and (loc,hit[3]) not in seen:
                seen.add((loc,hit[3]))
                report.append(f"Diagnostic {loc[0]}:{loc[1]}:{hit[2]}: {hit[3]}")
                remaining = 40
        elif line.startswith(("PANIC", "backtrace:")):
            remaining = 0
        elif remaining and not re.match(r"^(inst|[A-Za-z] : (Type |Field |Grading |Layers |I → |Atlas |J G |Table |I$|L$))", line):
            report.append(line)
            remaining -= 1
    print("\n".join(report)[:130000], flush=True)


def build(targets):
    """Compile the transitive closure of targets in a single lake env.
    CI creates a fresh directory per job. Only previous steps of the same
    checkout can supply compiled project modules.
    """
    graph, order = sources()
    out = Path(os.environ["CI_LEAN_DIR"]).resolve(strict=True)
    needed = set(targets)
    if not needed or not needed <= graph.keys():
        raise SystemExit(f"Missing or invalid build targets: {targets}")
    for name in reversed(order):
        if name in needed:
            needed.update(mod for mod in graph[name] if mod in graph)

    def compile_module(name):
        path = Path(*name.split("."))
        result = (out / path).with_suffix(".olean")
        if result.exists():
            return True
        result.parent.mkdir(parents=True, exist_ok=True)
        print(f"Compiling {name}", flush=True)
        start = time.monotonic()
        try:
            proc = subprocess.run(["lean", "-o", str(result), str(path.with_suffix(".lean"))],
                                  cwd=ROOT, timeout=300, check=True, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as exc:
            output = exc.stdout or ""
            if isinstance(output, bytes):
                output = output.decode(errors="replace")
            print(f"{output}\n{name}: {exc}", flush=True)
            result.unlink(missing_ok=True)
            return False
        elapsed = time.monotonic() - start
        print(f"{proc.stdout}  {name}: {elapsed:.1f}s, {result.stat().st_size} bytes", flush=True)
        return True

    # Start a module only after successful compilation of every project import.
    # Prioritize the longest remaining chains when independent branches are ready.
    deps = {name: set(graph[name]) & needed for name in order if name in needed}
    height = dict.fromkeys(deps, 0)
    for name in reversed(deps):
        for dep in deps[name]:
            height[dep] = max(height[dep], height[name]+1)
    schedule = TopologicalSorter(deps)
    schedule.prepare()
    failed = set()
    pending, running = [], {}
    workers = min(3, max(1, int(os.environ.get("CI_LEAN_WORKERS", "1"))))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while schedule.is_active():
            for name in schedule.get_ready():
                if failed.intersection(deps[name]):
                    failed.add(name)
                    print(f"Blocked by failed dependency: {name}", flush=True)
                    schedule.done(name)
                else:
                    pending.append(name)
            pending.sort(key=height.get)
            while pending and len(running) < workers:
                name = pending.pop()
                running[pool.submit(compile_module, name)] = name
            if running:
                done, _ = wait(running, return_when=FIRST_COMPLETED)
                for job in done:
                    name = running.pop(job)
                    if not job.result():
                        failed.add(name)
                    schedule.done(name)
    if failed:
        diagnose(graph, order, failed, out)
        raise SystemExit(f"Failed or blocked modules: {sorted(failed)}")
    print(f"Compiled closure of {len(needed)} modules", flush=True)


def validate(output, expected):
    found = Counter()
    for name, deps in RESULT.findall(output):
        found[name] += 1
        extra = {a.strip() for a in deps.split(",") if a.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"{name}: unexpected axioms {sorted(extra)}")
    wanted = Counter(expected)
    if found != wanted:
        raise SystemExit(f"Audit mismatch: missing {wanted-found}, unexpected {found-wanted}")
    print(f"Checked axiom dependencies of {len(found)} declarations")


def audit():
    cmd = ["lean"] if "CI_LEAN_DIR" in os.environ else ["lake", "env", "lean"]
    proc = subprocess.run([*cmd, "Audit.lean"], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        print(proc.stdout)
        raise SystemExit(proc.returncode)
    validate(proc.stdout, entries())


if __name__ == "__main__":
    if "CI_LEAN_DIR" in os.environ:
        os.environ["LEAN_PATH"] = os.pathsep.join([os.environ["CI_LEAN_DIR"], os.environ["LEAN_PATH"]])
    if sys.argv[1:] == ["sources"]:
        sources()
    elif sys.argv[1:2] == ["build"]:
        build(sys.argv[2:])
    elif sys.argv[1:] == ["audit"]:
        audit()
    else:
        raise SystemExit("usage: python3 ci.py {sources|build TARGET...|audit}")
