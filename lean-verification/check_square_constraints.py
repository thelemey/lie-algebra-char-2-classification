"""Compare all quotient columns from note 256 with the Lean data."""
import sys
from ast import literal_eval
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "classification-process"))
from squares59 import addto, compute


def read_vector(source, name):
    block = source.split(f"def {name} :", 1)[1].split("\n\n", 1)[0]
    return literal_eval(block.split("!", 1)[1])


def quotient():
    _, rows = compute()
    basis = rows.pivots
    free = sorted(set(range(59)) - set(basis))
    assert len(free) == 8
    for i in sorted(basis):
        assert basis[i][i] == 1
        for j in sorted(basis):
            if i != j and j in basis[i]:
                addto(basis[i], basis[j], basis[i][j])
    data = []
    for i in range(59):
        if i in basis:
            assert set(basis[i]) - set(free) == {i} and basis[i][i] == 1
        # The relation e_i + sum a_j e_j = 0 gives the column (a_j) in characteristic 2.
        col = basis.get(i, {i: 1})
        data.append(sum(col.get(j, 0) * 8**(7 - a) for a, j in enumerate(free)))
    return free, data


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    source = (ROOT / "LieCharTwo" / "SquareConstraints.lean").read_text(encoding="utf-8")
    free, data = quotient()
    assert free == read_vector(source, "free")
    assert data == read_vector(source, "data")
    print("SquareConstraints: all 59 columns and 8 free indices agree")
