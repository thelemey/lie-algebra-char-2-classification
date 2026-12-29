"""Representatives for notes 244-247. No database or cached brackets.
python3 -B eight_marked.py 7            # generate and check parameters
python3 -B eight_marked.py 7 --full     # all Jacobi identities, needs C++17
python3 -B eight_marked.py 7 --full --jobs 2
"""
from itertools import chain
from pathlib import Path
from functools import lru_cache
import argparse
import subprocess
import tempfile

from eight_table import Table8, field, total


def partitions(weight, number, ceiling=None):
    if number == 0:
        if weight == 0:
            yield ()
        return
    if weight < number:
        return
    top = min(weight-number+1, weight if ceiling is None else ceiling)
    for i in range(top, 0, -1):
        for p in partitions(weight-i, number-1, i):
            yield (i,) + p


def labels(n):
    """type, partition after deletion, marked length, choice of theta."""
    assert n >= 4
    for delta in (0, 1):
        for s in range(1, 5):
            for part in partitions(n-2-delta, s):
                for ell in sorted(set(part)):
                    for bit in range(2 if s == 4 else 1):
                        yield delta, part, ell, bit


def name(label):
    delta, part, ell, bit = label
    return f"{delta}:" + ".".join(map(str, part)) + f":{ell}:{bit}"


@lru_cache(maxsize=None)
def ground(a):
    # For larger fields pass a multiplication table directly to model().
    return field(a, {3:11, 4:19, 5:37, 6:67, 7:131, 8:283, 9:529, 10:1033}[a])


def blocks(label):
    d, p, ell, bit = label
    tail = list(p)
    tail.remove(ell)
    if d == 0:
        return [ell] if not tail else [tail[0], ell] + tail[1:]
    return [ell, 1] if not tail else [tail[0], 1, ell] + tail[1:]


def model(label, F=None):
    d, p, ell, bit = label
    assert d in (0, 1) and 1 <= len(p) <= 4 and bit in range(1 + (len(p) == 4))
    h = sum(p) + d
    assert h >= 2
    if F is None:
        F = ground(h+1)
    assert len(F) == 1 << (h+1)
    order = blocks(label)
    starts = []
    pos = 1
    for length in order:
        starts.append(pos)
        pos += length
    assert pos == h+1
    lam = list(range(len(F)))
    mu, nu, sigma = [], [], []
    for z in lam:
        f, y = [0], z
        for j in range(h):
            y = F[y][y]
            f.append(y ^ z)
        v = [0]*4
        m = f[starts[1]] if len(starts)>1 else f[1]
        e = 0
        if d:
            j = starts[2] if len(starts)>2 else 1
            e = total(f[j:j+ell])
            v[0], v[1] = F[m][m], F[e][e]^e
            if len(starts) == 5:
                v[2] = f[starts[4]]
        else:
            for j, a in enumerate(starts[2:]):
                v[2*j] = f[a]
        mu.append(m)
        nu.append(v)
        sigma.append(F[m][e] ^ (m if bit else 0))
    E = Table8(F, lam, mu, nu, sigma)
    assert any(mu) and not any(E.R)
    assert any(map(any,E.omega)) == bool(d)
    return E


def verify(args):
    label, exe, folder = args
    E = model(label)
    if exe:
        E.lower = lru_cache(maxsize=None)(E.lower)
        E.mixed = lru_cache(maxsize=None)(E.mixed)
        ad = E.brackets()
        E.lower.cache_clear()
        E.mixed.cache_clear()
        with tempfile.TemporaryDirectory(dir=folder) as work:
            fn = Path(work)/'table'
            E.write(ad, fn)
            with fn.open() as stream:
                info = subprocess.check_output([exe], stdin=stream, text=True)
        return name(label) + ' ' + info.strip()
    return name(label)


def run():
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, choices=range(4,12))
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--jobs', type=int, default=1)
    ns = parser.parse_args()
    if ns.n > 8 and ns.full:
        parser.error('Full tables need substantial resources. Use --full for rank <= 8.')
    ls = list(labels(ns.n))
    assert len(ls) == len(set(ls))
    with tempfile.TemporaryDirectory(dir='.') as tmp:
        exe = None
        if ns.full:
            exe = Path(tmp).resolve()/'check'
            src = Path(__file__).with_name('check_eight_table.cpp')
            subprocess.run(['g++','-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
        inputs = [(label, exe, tmp) for label in ls]
        if ns.jobs == 1:
            for item in inputs:
                print(verify(item), flush=True)
        else:
            from multiprocessing import Pool
            with Pool(ns.jobs) as pool:
                for line in pool.imap(verify, inputs):
                    print(line, flush=True)
    print(f"rank {ns.n}, labels {len(ls)}, models OK, full={ns.full}")


if __name__ == '__main__':
    run()
