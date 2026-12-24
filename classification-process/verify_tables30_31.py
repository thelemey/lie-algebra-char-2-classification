"""Independent checks for tables30_31.json. Standard library only, no project imports."""
from itertools import combinations
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run without -O")

# Three bit planes. A single integer stores a vector of at most 1024 field elements.
S = 1024
MASK = (1 << S) - 1


def pack(i, x):
    return sum(1 << (i + s * S) for s in range(3) if x & (1 << s))


def get(v, i):
    return ((v >> i) & 1) | (((v >> (i+S)) & 1) << 1) | (((v >> (i+2*S)) & 1) << 2)


def alpha(v):
    high = v >> (2*S)
    return ((v << S) & ((1 << (3*S))-1)) ^ high ^ (high << S)


def multiples(v):
    a = alpha(v)
    b = alpha(a)
    return (0, v, a, v ^ a, b, v ^ b, a ^ b, v ^ a ^ b)


inverse = [None] + [
                    next(j for j, v in enumerate(multiples(pack(0, i))) if v == 1)
                    for i in range(1, 8)]


class Span:
    def __init__(self):
        self.rows = {}

    def insert(self, v):
        while v:
            label = (v | (v >> S) | (v >> (2*S))) & MASK
            i = label.bit_length() - 1
            x = get(v, i)
            if i not in self.rows:
                normalized = multiples(v)[inverse[x]]
                self.rows[i] = multiples(normalized)
                return True
            v ^= self.rows[i][x]
        return False

    def rank(self):
        return len(self.rows)


def verify(name, table):
    n = table['dimension']
    assert n in (30, 31)
    mask = sum(((1 << n)-1) << (s*S) for s in range(3))
    mat = [[{} for j in range(n)] for i in range(n)]
    for i, j, entries in table['brackets']:
        assert 0 <= i < j < n and entries and not mat[i][j]
        for k, c in entries:
            assert 0 <= k < n and 1 <= c <= 7 and k not in mat[i][j]
            mat[i][j][k] = mat[j][i][k] = c
    adj = []
    data = []
    for i in range(n):
        positions = [(k*n, j*n, c) for j in range(n) for k, c in mat[i][j].items()]
        data.append(positions)
        adj.append(sum(pack(k+j//n, c) for k, j, c in positions))

    def left(i, v):
        mm = multiples(v)
        w = 0
        for target, source, c in data[i]:
            w ^= ((mm[c] >> source) & mask) << target
        return w

    def inner(x):
        a = 0
        for k, c in x.items():
            a ^= multiples(adj[k])[c]
        return a

    # ad([x,y]) = ad(x) ad(y) + ad(y) ad(x) tests every third argument.
    for i, j in combinations(range(n), 2):
        assert left(i, adj[j]) ^ left(j, adj[i]) == inner(mat[i][j])

    envelope = Span()
    for v in adj:
        assert envelope.insert(v)
    for i, v in enumerate(adj):
        power = left(i, v)
        if envelope.insert(power):
            # A new generator is ad(x)^2. Its square is ad(x)^4.
            assert n == 30
            fourth = left(i, left(i, power))
    assert envelope.rank() == 31
    if n == 30:
        assert not envelope.insert(fourth)

    deriv = Span()
    for i, j in combinations(range(n), 2):
        rows = [0] * n
        for r in range(n):
            for k, c in mat[r][j].items():
                rows[k] ^= pack(r*n+i, c)
            for k, c in mat[i][r].items():
                rows[k] ^= pack(r*n+j, c)
            for k, c in mat[i][j].items():
                rows[r] ^= pack(r*n+k, c)
        for row in rows:
            deriv.insert(row)
    der_dim = n*n - deriv.rank()

    # Each retained word is an actual product of adjoint matrices.
    span = Span()
    words = []
    for v in adj:
        assert span.insert(v)
        words.append((v, 1))
    depth = 1
    for v, length in words:
        for i in range(n):
            w = left(i, v)
            if span.insert(w):
                depth = length + 1
                words.append((w, depth))
        if span.rank() == n*n:
            break
    assert span.rank() == n*n
    print(name, "dim", n, "nonzero pairs", len(table['brackets']), "ad and squares",
          envelope.rank(), "Der", der_dim, "associative span", span.rank(), "depth", depth)
    return der_dim


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("tables30_31.json").read_text(encoding="utf-8"))
    for name in ("N", "S", "lambda0", "lambda1"):
        assert verify(name, data[name]) == (38 if name in ("N", "S") else 32)
