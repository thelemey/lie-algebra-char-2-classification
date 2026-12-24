"""Write the four representatives of notes 94 and 100. Use --write to replace the JSON."""
from itertools import combinations
from pathlib import Path
import json
import sys
from check_rank3_30 import nil_model, semisimple_model
from check_lift31 import basis3, H3, full

path = Path(__file__).with_name("tables30_31.json")


def tables():
    nil, _, _ = nil_model()
    a0, a1 = semisimple_model()
    for name in ("N", "S"):
        rows = []
        for i, j in combinations(range(30), 2):
            # In S we take A=alpha. L(A)=L(0)+A*(L(0)+L(1)).
            p = (nil if name == "N" else a0)[i][j]
            q = 0 if name == "N" else p ^ a1[i][j]
            row = [[k, (p >> k & 1) + 2 * (q >> k & 1)] for k in range(30)
                   if (p | q) >> k & 1]
            if row:
                rows.append([i, j, row])
        yield name, 30, rows
    basis = basis3 + H3
    for lam in (0, 1):
        g = full((1, 2, 4), lam, 0)
        rows = []
        for i, j in combinations(range(31), 2):
            row = sorted([basis.index(k), c] for k, c in g[basis[i], basis[j]].items() if c)
            if row:
                rows.append([i, j, row])
        yield "lambda" + str(lam), 31, rows


def encode():
    lines = ['{', '  "field": "F2[alpha]/(alpha^3+alpha+1)",',
             '  "encoding": "a+2b+4c denotes a+b*alpha+c*alpha^2",',
             '  "indices": "zero-based",',
             '  "format": "[i,j,[[k,coefficient],...]], i<j; omitted entries vanish",']
    for name, dim, rows in tables():
        lines.append('  "' + name + '": {"dimension": ' + str(dim) + ', "brackets": [')
        lines.append(',\n'.join('    ' + json.dumps(row, separators=(',', ':')) for row in rows))
        lines.append('  ]},')
    lines[-1] = '  ]}'
    return '\n'.join(lines + ['}', ''])


if __name__ == "__main__":
    data = encode()
    if sys.argv[1:] == ["--write"]:
        path.write_text(data, encoding="utf-8")
    elif data != path.read_text(encoding="utf-8"):
        raise ValueError("Stored tables differ from the reconstruction")
    print("Four tables reproduced.")
