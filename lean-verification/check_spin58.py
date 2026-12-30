"""Rebuild the envelope and the regular frame of Note 204 over F8."""
from check_model59 import ROOT, columns, triple
from check_torus59 import render_basis
import spin58
from model59 import addto, bracket, mul, Rows
from types import SimpleNamespace


def envelope():
    labels, ad, pair = spin58.build()
    diag = tuple(1 << i if 26 <= i < 58 else 0 for i in range(59))
    raw = [tuple(row) + (diag[i],) for i, row in enumerate(ad)] + [diag]
    tab = SimpleNamespace(ad=[[{j: 1 for j in spin58.bits(x)} for x in row] for row in raw])
    sq = [spin58.echelon(raw)(spin58.mul(row, row)) for row in raw]
    return tab, labels, pair, [{i: 1 for i in spin58.bits(x)} for x in sq]


def frame(tab, labels, pair):
    def sigma(y):
        for name, c in [('u0', 6), ('U0', 1), ('f', 2)]:
            x = labels.index(name)
            a = y.get(pair[x].bit_length() - 1, 0)
            addto(y, bracket(tab, {x: 1}, y), c)
            addto(y, {x: 1}, mul[a][mul[c][c]])
        return y

    tor = [sigma({0: 1}), sigma({1: 1}), {58: 1}]
    tor[0][58] = 4
    tor[1][58] = 6
    roots = []
    for a in range(1, 8):
        rows = Rows()
        for i in range(58):
            x = {i: 1}
            for j, t in enumerate(tor):
                y = bracket(tab, t, x)
                if a >> j & 1 == 0:
                    addto(y, x)
                x = y
            rows.insert(x)
        assert len(rows) == 8
        for i, x in sorted(rows.pivots.items()):
            for j, y in rows.pivots.items():
                if j != i and i in y:
                    addto(y, x, y[i])
        block = list(rows.pivots.values())
        for u in block:
            for j, t in enumerate(tor):
                assert bracket(tab, t, u) == (u if a >> j & 1 else {}), (a, u, tor)
        roots.append(block)
    return tor, roots


def render():
    tab, labels, pair, sq = envelope()
    tor, blocks = frame(tab, labels, pair)

    # Replace v0 by v0 + t. This keeps all frame vectors within six slots.
    assert labels[12] == "v0" and labels[1] == "t"

    def change(x):
        y = dict(x)
        addto(y, {1: 1}, x.get(12, 0))
        return y

    basis = [change({i: 1}) for i in range(59)]
    table = SimpleNamespace(ad=[[change(bracket(tab, x, y)) for y in basis] for x in basis])
    addto(sq[12], sq[1])
    addto(sq[12], tab.ad[12][1])
    squares = [change(x) for x in sq]
    for i, x in enumerate(basis):
        for j in range(59):
            assert table.ad[i][j] == table.ad[j][i]
            assert bracket(table, {i: 1}, table.ad[i][j]) == bracket(table, squares[i], {j: 1})
    rows = ",\n    ".join(map(columns, table.ad))
    values = ",\n    ".join("(" + ",".join(map(str, triple(x))) + ")" for x in squares)
    data = f"def data : Data :=\n  ![{rows}]\n\ndef squares : I → Row :=\n  ![{values}]\n"
    chart = render_basis(table, list(map(change, tor)), [list(map(change, block)) for block in blocks],
                         [0, 1, 58], [0, 1, 2])
    return {"SpinData58": data, "SpinTorus58": chart}


if __name__ == "__main__":
    import sys
    for name, expected in render().items():
        path = ROOT / "LieCharTwo" / (name + ".lean")
        before, after = path.read_text(encoding="utf-8").split("-- BEGIN DATA\n")
        data, tail = after.split("-- END DATA\n")
        if sys.argv[1:] == ["--write"]:
            path.write_text(before + "-- BEGIN DATA\n" + expected + "-- END DATA\n" + tail,
                            encoding="utf-8")
        elif data != expected:
            raise SystemExit("Incorrect certificate for Note 204 in " + name)
    print("Verified the 59-dimensional envelope of spin58, the torus and all 42 inverses")
