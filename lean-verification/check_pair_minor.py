"""Cross-check the Lean input for note 249 against the current bracket generator."""
from ast import literal_eval
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "classification-process"))
from eight_pair_rank import insert, matrix, model


def read_vector(source, name):
    block = source.split(f"def {name} :", 1)[1].split("\n\n", 1)[0]
    return literal_eval(block.split("!", 1)[1])


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    source = (ROOT / "LieCharTwo" / "PairMinor.lean").read_text(encoding="utf-8")
    rows = read_vector(source, "rows")
    cols = read_vector(source, "cols")
    data = read_vector(source, "data")
    table = model(((1, 1),))
    assert table.F == literal_eval(
        source.split("def times :", 1)[1].split("\n\n", 1)[0].split(":=", 1)[1]
        .replace("!", "").strip()
    )
    lines = list(matrix(table))
    assert len(lines) == 122
    pivots, selected, columns = {}, [], []
    for i, line in enumerate(lines):
        j = insert(pivots, line, table.F, table.inv)
        if j is not None:
            selected.append(i)
            columns.append(j)
    assert selected == rows and columns == cols
    assert len(rows) == len(cols) == len(data) == 21
    for i, row in enumerate(rows):
        for j, col in enumerate(cols):
            encoded = (data[i] >> (3 * (20 - j))) & 7
            actual = lines[row].get(col, 0)
            assert encoded == actual, (row, col, encoded, actual)
    print("PairMinor: pivot indices and all 441 entries agree with eight_pair_rank.py")


if __name__ == "__main__":
    main()
