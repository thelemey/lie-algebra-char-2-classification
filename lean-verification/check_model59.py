"""Regenerate the packed table and the 59 square witnesses in ModelData59.lean."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "classification-process"))
from model59 import build, bracket, weight


def triple(row):
    # Three 9-bit slots per bracket. The low 3 bits encode a field element.
    assert len(row) <= 3
    assert all(0 <= i < 59 and 1 <= c < 8 for i, c in row.items())
    return [8 * i + c for i, c in sorted(row.items())] + [0] * (3 - len(row))


def columns(row):
    slots = [triple(v) for v in row]
    assert len(slots) == 59
    words = [sum(s[p] << (9*j) for j, s in enumerate(slots)) for p in range(3)]
    for j in range(59):
        assert [(a >> (9*j)) & 511 for a in words] == slots[j]
    return "(" + ",".join(hex(a) for a in words) + ")"


def square(tab, i):
    v = {}
    for p in range(3):
        j = weight.index(1 << p)
        c = bracket(tab, {i: 1}, tab.ad[i][j]).get(j, 0)
        if c:
            v[p] = c
    return "(" + ",".join(map(str, triple(v))) + ")"


def render():
    tab = build()
    rows = ",\n    ".join(map(columns, tab.ad))
    squares = ",\n    ".join(square(tab, i) for i in range(59))
    return f"def data : Data :=\n  ![{rows}]\n\ndef squares : I → Row :=\n  ![{squares}]\n"


if __name__ == "__main__":
    path = ROOT / "LieCharTwo" / "ModelData59.lean"
    source = path.read_text(encoding="utf-8")
    before, after = source.split("-- BEGIN DATA\n")
    data, tail = after.split("-- END DATA\n")
    expected = render()
    if sys.argv[1:] == ["--write"]:
        path.write_text(before + "-- BEGIN DATA\n" + expected + "-- END DATA\n" + tail,
                        encoding="utf-8")
    elif data != expected:
        raise SystemExit("Packed Lean data differ from model59.build() or the square witnesses")
    else:
        print("59 x 59 brackets and 59 square witnesses match the corrected model")
