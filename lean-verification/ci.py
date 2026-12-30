"""Import and axiom checks for the verified library, run from lean-verification."""
from collections import Counter
from pathlib import Path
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
    print(f"{len(seen)-1} modules reachable, {len(entries())} audit entries")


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
    proc = subprocess.run(["lake", "env", "lean", "Audit.lean"], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        print(proc.stdout)
        raise SystemExit(proc.returncode)
    validate(proc.stdout, entries())


if __name__ == "__main__":
    if sys.argv[1:] == ["sources"]:
        sources()
    elif sys.argv[1:] == ["audit"]:
        audit()
    else:
        raise SystemExit("usage: python3 ci.py {sources|audit}")
