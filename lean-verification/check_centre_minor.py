"""Regenerate the 27 selected commutator equations for note 253 and check the Lean input."""
import sys
from ast import literal_eval
from pathlib import Path
from itertools import combinations

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "classification-process"))
import centres59 as c


def certificate():
    tab = c.build()
    c.verify(tab)
    spaces = [list(c.check(tab, *t)) for t in c.family(tab)]
    basis = c.linear(tab, c.cocycles(tab), spaces)
    assert len(basis) == 8
    pairs = list(combinations(range(8), 2))
    pivots = c.Rows()
    selected, sources = [], []
    for torus, space in enumerate(spaces):
        for weight, (vs, bi, _) in enumerate(space, 1):
            ops = [c.mm(bi, c.matrix(z, vs)) for z in basis]
            eq = [c.comm(ops[i], ops[j]) for i, j in pairs]
            for i in range(8):
                for j in range(8):
                    row = [col[i][j] for col in eq]
                    if pivots.insert(dict(enumerate(row))):
                        sources.append((torus, weight, i, j))
                        selected.append(row)
    assert len(selected) == 27
    first = [int(p == (0, 7)) for p in pairs]
    mat = [first] + selected
    inv = c.inverse(mat)
    assert c.mm(inv, mat) == [[int(i == j) for j in range(28)] for i in range(28)]
    assert {p: row[0] for p, row in zip(pairs, inv) if row[0]} == {
        (0, 7): 1, (1, 5): 6, (2, 4): 6, (3, 6): 1
    }
    return mat, inv, sources


def read_matrix(source, name):
    block = source.split(f"def {name} :", 1)[1].split("\n\n", 1)[0]
    rows = literal_eval(block.split("!", 1)[1])
    assert len(rows) == 28 and all(0 <= row < 8**28 for row in rows)
    return [[int(digit) for digit in f"{row:028o}"] for row in rows]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    source = (ROOT / "LieCharTwo" / "CentreMinor.lean").read_text(encoding="utf-8")
    mat, inv, sources = certificate()
    assert mat == read_matrix(source, "data")
    assert inv == read_matrix(source, "inverse")
    print("Selected rows (torus from 0, weight from 1, row, column)", sources)
    print("CentreMinor: 27 equations, coordinate (0,7) and inverse agree")
