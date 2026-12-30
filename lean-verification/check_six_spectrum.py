"""Generate and validate the eigenbasis certificate for the operator in note 257."""
from contextlib import redirect_stdout
from pathlib import Path
import sys
from check_six_torus import SOURCE, matrix, programmed

TARGET = Path(__file__).resolve().parent / "LieCharTwo" / "SixSpectrum.lean"


def pack(values):
    return "(" + ",".join(hex(sum(((a >> bit) & 1) << j for j, a in enumerate(values)))
                         for bit in range(3)) + ")"


def block(name, rows):
    return f"def {name} : I → Row :=\n  ![" + ",\n    ".join(map(pack, rows)) + "]\n"


def generate(A):
    from grading59 import test
    from centres59 import inverse
    B = matrix(A, programmed())
    spaces = test(A, programmed())
    V = [[x.get(j, 0) for j in range(59)] for t in range(8) for x in spaces[t]]
    labels = [t for t in range(8) for _ in spaces[t]]
    assert labels == [0] * 3 + [i for i in range(1, 8) for _ in range(8)]
    return "\n".join([block("operatorT", list(map(list, zip(*B)))), block("vectors", V),
                      block("dual", inverse(V)), "def labels : Row := " + pack(labels) + "\n"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    sys.path.insert(0, str(SOURCE))
    with redirect_stdout(sys.stderr):
        from grading59 import table
        data = generate(table())
    if sys.argv[1:] == ["--emit"]:
        print(data, end="")
    else:
        text = TARGET.read_text(encoding="utf-8")
        assert text.split("-- BEGIN DATA\n")[1].split("-- END DATA")[0] == data
        print("SixSpectrum: operator, eigenvectors, inverse and eigenvalues agree")
