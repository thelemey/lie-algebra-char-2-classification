"""Cross-check all 26 rows and all 16 polynomial changes in PlaneData."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "classification-process"))
import spin58


def code(x):
    if x == 0:
        return 26
    if x == 3:  # h + t
        return 27
    i = x.bit_length() - 1
    assert x == 1 << i and i < 26
    return i


def pack(xs):
    return sum(code(x) << (5*j) for j, x in enumerate(xs))


def check():
    labels, adj, pair = spin58.build()
    table = [column[:26] for column in adj[:26]]
    linear, quadratic = [], []
    for i, label in enumerate(labels):
        if label[0] in "uUfg":
            linear.append(pack(table[i]))
            quadratic.append(pack([1 << i if pair[i] == 1 << j else 0 for j in range(26)]))
    for i in range(4, 10):
        n = list(spin58.mul(table[2], table[i]))
        n[3] = 1 << i
        n[labels.index(spin58.dual(labels[i]))] = 1 << 2
        linear.append(pack(n))
        quadratic.append(pack([0] * 26))
    axes = [i for j in (2, 1, 3) for i in range(26)
            if table[0][i] == (j % 2 << i) and table[1][i] == (j // 2 << i)]
    assert len(axes) == 24 and len(linear) == len(quadratic) == 16
    data = (ROOT / "LieCharTwo" / "PlaneData.lean").read_text(encoding="utf-8")
    fields = data.split("-- BEGIN DATA")[1].split("-- END DATA")[0]
    for name, values in {"rows": list(map(pack, table)), "linear": linear,
                         "quadratic": quadratic, "axes": axes,
                         "dual": list(map(code, pair[:26]))}.items():
        body = fields.split(f"def {name} :", 1)[1].split(":=", 1)[1].split("def ", 1)[0]
        actual = [int(x, 0) for x in re.findall(r"0x[0-9a-f]+|[0-9]+", body)]
        if values != actual:
            raise ValueError(f"{name} disagrees with spin58")
    print("PlaneData agrees with spin58 on brackets, changes, weight spaces and duals")


if __name__ == "__main__":
    check()
