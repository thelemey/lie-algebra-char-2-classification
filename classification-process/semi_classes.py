"""Enumerate the ordinary semisimple-character labels in Notes 185 and 200.

Usage: python3 semi_classes.py 6 --list
Indices of blocks and positions in the Python output start at zero.
Only the standard library is needed.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
from argparse import ArgumentParser


def partitions(m, s, floor=1):
    if s == 0:
        if m == 0:
            yield ()
        return
    for part in range(floor, m//s+1):
        for rest in partitions(m-part, s-1, part):
            yield (part,)+rest


def blocks(lengths, mark):
    out = []
    for length, count in sorted(Counter(lengths).items()):
        if length == mark:
            out.append(1)
            count -= 1
        if count:
            out.append(count)
    return tuple(out)


@lru_cache(None)
def profiles(sizes, pair_count):
    """Each tuple contains a sorted list of block pairs with repetitions."""
    types = list(combinations_with_replacement(range(len(sizes)),2))
    ans = []
    for pairs in combinations_with_replacement(types,pair_count):
        used = Counter(i for p in pairs for i in p)
        if all(v<=sizes[i] for i,v in used.items()):
            ans.append(pairs)
    return tuple(ans)


def labels(n):
    if n < 5:
        raise ValueError("n must be at least five")
    m = n-2
    yield ("pure", (m,), m, ())
    for s,kinds in [(2,("prop","two")), (3,("triangle",))]:
        for lengths in partitions(m,s):
            for mark in sorted(set(lengths)):
                for tag in kinds:
                    yield (tag,lengths,mark,())
    for s in range(3,min(6,m)+1):
        for lengths in partitions(m,s):
            for mark in sorted(set(lengths)):
                sizes = blocks(lengths,mark)
                for k in range(s-3,s//2+1):
                    for pairs in profiles(sizes,k):
                        yield ("line",lengths,mark,pairs)


def category(label):
    tag,lengths,mark,pairs = label
    if tag != "line":
        return "185"
    if not pairs or (mark==1 and lengths.count(1)>=2 and pairs==((0,1),)):
        return "194"
    return "s%d-r%d" % (len(lengths), 2*len(pairs))


def counts(n):
    c = Counter(map(category,labels(n)))
    order = ("185","194","s3-r2","s4-r2","s4-r4","s5-r4","s6-r6")
    return tuple(c[tag] for tag in order)+(sum(c.values()),)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("n",type=int)
    p.add_argument("--list",action="store_true",help="also show all class labels")
    args = p.parse_args()
    print("n: 185 194 (3,2) (4,2) (4,4) (5,4) (6,6) total")
    print(str(args.n)+":",*counts(args.n))
    if args.list:
        for index,label in enumerate(labels(args.n),1):
            print(index,category(label),*label)
