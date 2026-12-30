"""Verify the displayed witness in §3 of note 257 by ordinary matrix powers."""
from ast import Assign, FunctionDef, literal_eval, parse
from pathlib import Path
import re
import sys

SOURCE = Path(__file__).resolve().parents[1] / "classification-process"


def displayed(path):
    body = path.read_text(encoding="utf-8").split("x={}&")[1].split(r"\end{aligned}")[0]
    expr = re.sub(r"[\\{}\s&.]", "", body)
    out = {}
    for term in expr.split("+"):
        coeff, index = term.split("e_")
        i, c = int(index), int(coeff or "1")
        assert i not in out and 0 <= i < 59 and 1 <= c < 8
        out[i] = c
    return out


def programmed():
    tree = parse((SOURCE / "grading59.py").read_text(encoding="utf-8"))
    fn, = [f for f in tree.body if isinstance(f, FunctionDef) and f.name == "verify_torus"]
    expr, = [s.value for s in fn.body if isinstance(s, Assign)
             and getattr(s.targets[0], "id", None) == "x"]
    return literal_eval(expr)


# Carryless multiplication reduced modulo z^3 + z + 1.
def prod(a, b):
    r = 0
    for _ in range(3):
        if b & 1:
            r ^= a
        b >>= 1
        a = (a << 1) ^ (11 if a & 4 else 0)
    return r


M = [[prod(a, b) for b in range(8)] for a in range(8)]
N = range(59)


def matrix(A, x):
    rows = [[0] * 59 for _ in N]
    for i, c in x.items():
        for j in N:
            for h, d in A[i][j].items():
                rows[int(h)][j] ^= M[c][d]
    return rows


def squared(rows):
    out = [[0] * 59 for _ in N]
    for i, row in enumerate(rows):
        for j, a in enumerate(row):
            if a:
                for h, b in enumerate(rows[j]):
                    out[i][h] ^= M[a][b]
    return out


def dimension(rows):
    pivots = {}
    for values in rows:
        row = list(values)
        for j, a in enumerate(row):
            if not a:
                continue
            if j not in pivots:
                inv = M[a].index(1)
                pivots[j] = [M[inv][b] for b in row]
                break
            for i, b in enumerate(pivots[j]):
                row[i] ^= M[a][b]
    return len(pivots)


def inspect(A, x):
    B = matrix(A, x)
    C = squared(B)
    D = squared(C)
    E = squared(D)
    dims = [59 - dimension([[B[i][j] ^ (t if i == j else 0) for j in N]
                            for i in N]) for t in range(8)]
    rank = dimension([sum(rows, []) for rows in (B, C, D)])
    return E == B, not any(map(any, E)), rank, dims


def check():
    if not __debug__:
        raise RuntimeError("Run without -O")
    x = programmed()
    for ext in ("md", "tex"):
        name = SOURCE / ("257-six-grades." + ext)
        assert displayed(name) == x, f"{name} and verify_torus disagree"
    sys.path.insert(0, str(SOURCE))
    from grading59 import table, squares, test
    A = table()
    # Check that all adjoint squares are inner, then compare the matrices directly.
    basis = [matrix(A, {i: 1}) for i in N]
    assert dimension(sum(B, []) for B in basis) == 59
    for B, v in zip(basis, squares(A), strict=True):
        assert squared(B) == matrix(A, v)
    assert inspect(A, x) == (True, False, 3, [3] + [8] * 7)
    assert test(A, x)
    print("G: faithful ad, 59 inner squares, B^8=B, independent B,B^2,B^4, 42 full ranks")


if __name__ == "__main__":
    check()
