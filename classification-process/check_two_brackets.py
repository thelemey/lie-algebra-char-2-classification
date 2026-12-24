#!/usr/bin/env python3
"""Note 89. Recover all products with distinct nonzero input weights over F_2."""
from itertools import product
from check_exterior import bits, xor, contract, mul

if not __debug__:
    raise RuntimeError("Run without -O")


def model(n, odd):
    if not odd:
        def entry(a, b, i, j):
            return (((b >> i) & 1) << j) ^ (((a >> j) & 1) << i)
        return n, entry

    mon = [x for x in range(1 << n) if x.bit_count() & 1]

    def entry(a, b, i, j):
        p = (1 << mon[i]) ^ contract(a, 1 << mon[i])
        q = (1 << mon[j]) ^ contract(b, 1 << mon[j])
        r = mul(contract(b, p), q) ^ mul(contract(a, q), p)
        return sum(((r >> x) & 1) << k for k, x in enumerate(mon))

    return len(mon), entry


def check(n, odd):
    d, entry = model(n, odd)
    roots = range(1, 1 << n)
    base = range(d)
    m = {}
    systems = 0

    def put(a, b, block):
        assert a != b and a and b
        if (a, b) in m:
            assert block == m[a, b]
        m[a, b] = block
        m[b, a] = list(map(list, zip(*block)))

    def seed(a, b):
        put(a, b, [[entry(a, b, i, j) for j in base] for i in base])

    def infer(a, b, c):
        # Known term [[b,c],a]. Recover [[a,b],c] and [[a,c],b].
        nonlocal systems
        if (a ^ b, c) in m and (a ^ c, b) in m:
            return
        systems += 1
        left, right = m[a, b], m[a, c]
        known, out = m[b, c], m[b ^ c, a]
        piv = {}
        for i, j, k in product(base, repeat=3):
            # Unknown columns ordered by outer argument, then inner output.
            s = (left[i][j] << (d*k)) ^ (right[i][k] << (d*d+d*j))
            y = xor(out[p][i] for p in bits(known[j][k]))
            while s:
                t = s.bit_length()-1
                if t not in piv:
                    piv[t] = s, y
                    break
                row, rhs = piv[t]
                s ^= row
                y ^= rhs
            if not s:
                assert not y
        assert len(piv) == 2*d*d
        values = []
        for t in range(2*d*d):
            row, rhs = piv[t]
            values.append(rhs ^ xor(values[h] for h in bits(row ^ (1 << t))))
        for shift, (u, v) in enumerate(((a ^ b, c), (a ^ c, b))):
            put(u, v, [[values[shift*d*d+d*j+i] for j in base] for i in base])

    for s in roots:
        if s.bit_count() == 1:
            continue
        i = s & -s
        seed(i, s ^ i)
        if s.bit_count() == 2:
            seed(i, s)
            seed(s ^ i, s)
    count = len(m)//2
    for s in roots:
        if s.bit_count() < 3:
            continue
        i = s & -s
        for b in roots:
            if b & s == b and not b & i and b != s ^ i:
                infer(i, b, s ^ i ^ b)
        # At fixed union s, first treat symmetric differences of size >= 2.
        for r in roots:
            if r & s != r or (s ^ r).bit_count() < 2:
                continue
            for a in roots:
                if a & (s ^ r) == a and a != s ^ r:
                    infer(a, r, s ^ a)
        # One-bit difference. Evaluate the Jacobi identity on inputs
        # giving a basis on the smaller side of the nested pair.
        for t in bits(s):
            r = s ^ (1 << t)
            b = r & -r
            c = r ^ b
            target = {}
            for i, j in product(base, repeat=2):
                v = m[b, c][i][j]
                if not v:
                    continue
                rhs = [xor(m[b, c ^ s][i][p] for p in bits(m[c, s][j][k])) ^
                       xor(m[c, b ^ s][j][p] for p in bits(m[b, s][i][k])) for k in base]
                while v:
                    h = v.bit_length()-1
                    if h not in target:
                        target[h] = v, rhs
                        break
                    w, g = target[h]
                    v ^= w
                    rhs = [x ^ y for x,y in zip(rhs,g)]
                if len(target) == d:
                    break
            block = []
            for h in base:
                v, rhs = target[h]
                block.append([rhs[j] ^ xor(block[p][j] for p in bits(v ^ (1 << h))) for j in base])
            put(r, s, block)
    assert len(m) == len(roots)*(len(roots)-1)
    for (a, b), block in m.items():
        assert block == [[entry(a, b, i, j) for j in base] for i in base]
    print('odd' if odd else 'Witt', 'n', n, 'd', d, 'seeds', count, 'systems', systems,
          'ordered blocks', len(m), 'values', len(m)*d*d, flush=True)


if __name__ == '__main__':
    for n in (3, 4, 5):
        for odd in (False, True):
            check(n, odd)
