"""Regenerate note 257 from the filtered table and compare the normalized action with Lean."""
from ast import literal_eval
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "classification-process"))
from grading59 import G, m, mm, mul, symbols
from centres59 import inverse, inv

N = range(6)


def normalized():
    # Coordinates are local to each layer. Columns give the new basis in the old one.
    C = [[int(i == j) for j in N] for i in N]
    C[5][2], C[5][5] = 3, 2
    R = inverse(C)
    B = [[m(-1, x, -1, y).get(0, 0) for y in G[-1]] for x in G[-1]]
    # The new degree -2 basis vector is 5 times the old one.
    assert mm(list(zip(*C)), mm(B, C)) == [
        [5 if abs(i - j) == 3 else 0 for j in N] for i in N
    ]
    operators = []
    for x in G[0]:
        A = [[m(0, x, -1, y).get(i, 0) for y in G[-1]] for i in N]
        operators.append(mm(R, mm(A, C)))
    # Replace the first degree-zero vector by (x_0 + x_1)/(z+1).
    A, B = operators[:2]
    operators[0] = [[mul[inv[3]][A[i][j] ^ B[i][j]] for j in N] for i in N]
    return operators


def check():
    symbols()
    path = ROOT / "LieCharTwo" / "SixAction.lean"
    source = path.read_text(encoding="utf-8")
    block = source.split("def data :", 1)[1].split("\n\n", 1)[0].split(":=", 1)[1]
    data = literal_eval(block.strip().replace("!", ""))
    assert len(data) == 15
    assert all(len(row) == 6 and all(0 <= j <= 6 for j in row) for row in data)
    expected = [[[int(col == j) for j in N] for col in row] for row in data]
    assert normalized() == expected
    print("SixAction: 540 action entries and 36 bracket entries agree")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check()
