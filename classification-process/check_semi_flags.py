"""Independent orbit and series checks for Notes 199-201. No third-party modules."""
from itertools import combinations
from functools import reduce
from operator import xor
from semi_classes import partitions, profiles, counts

if not __debug__:
    raise RuntimeError("Run without -O")


def compositions(s):
    if s == 0:
        yield ()
    for i in range(1,s+1):
        for trail in compositions(s-i):
            yield (i,)+trail


def matching_pairs(vertices):
    """All partial matchings, using vertices rather than block capacities."""
    if not vertices:
        yield ()
        return
    i, *others = vertices
    yield from matching_pairs(others)
    for j in others:
        for rest in matching_pairs([v for v in others if v != j]):
            yield ((i,j),)+rest


def block_profile(sizes, pairs):
    b = [i for i,n in enumerate(sizes) for _ in range(n)]
    return tuple(sorted((b[i],b[j]) for i,j in pairs))


def edges_transform(s, edges, index, i, j, swap):
    # Action on wedge^2 of e_j -> e_j+e_i or an adjacent swap.
    def image(a):
        if swap:
            return [j if a==i else i if a==j else a]
        return [i,j] if a==j else [a]

    cols = [reduce(xor,(1<<index[tuple(sorted((a,b)))]
                        for a in image(u) for b in image(v) if a!=b),0)
            for u,v in edges]
    action = [0]
    for v in cols:
        action += [x^v for x in action]
    return action


def binary(s):
    edges = list(combinations(range(s),2))
    index = {x:i for i,x in enumerate(edges)}
    order = 1<<len(edges)
    # First compute orbits of upper triangular matrices. Over GF(2)
    # adjacent upper transvections generate this entire group.
    actions = [edges_transform(s,edges,index,i,i+1,False) for i in range(s-1)]
    swaps = [edges_transform(s,edges,index,i,i+1,True) for i in range(s-1)]
    orbit = [-1]*order
    total = 0
    for start in range(order):
        if orbit[start] >= 0:
            continue
        queue = [start]
        orbit[start] = total
        for v in queue:
            for g in actions:
                w = g[v]
                if orbit[w] < 0:
                    orbit[w] = total
                    queue.append(w)
        total += 1
    matchings = list(matching_pairs(list(range(s))))
    ids = {p:orbit[sum(1<<index[e] for e in p)] for p in matchings}
    assert len(set(ids.values())) == total == len(matchings)

    # Work on the graph of upper triangular orbits. Each additional
    # generator contributes edges from ALL matrices in each orbit.
    links = [set((orbit[x],orbit[g[x]]) for x in range(order)) for g in swaps]
    nprofiles = 0
    for sizes in compositions(s):
        cuts = {sum(sizes[:j]) for j in range(1,len(sizes))}
        parent = list(range(total))
        def root(i):
            while parent[i] != i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i
        for pos, moves in enumerate(links,1):
            if pos not in cuts:
                for u,v in moves:
                    parent[root(u)] = root(v)
        seen = {}
        for pairs,i in ids.items():
            label = block_profile(sizes,pairs)
            assert seen.setdefault(root(i),label) == label
        expected = {p for k in range(s//2+1) for p in profiles(sizes,k)}
        assert set(seen.values()) == expected and len(seen)==len(expected)
        nprofiles += len(expected)
    print("s, matrices, flags, upper triangular orbits, sum of orbit counts:",
          s,order,1<<(s-1),total,nprofiles)
    return order*(1<<(s-1))


def prod_poly(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]+=x*y
    return v


def numerator(s):
    # Common denominator product_{i=1..s}(1-X^i).
    out=[0]*(1+s*(s+1)//2)
    pairs=[p for p in matching_pairs(list(range(s))) if len(p)>=s-3]
    for c in compositions(s):
        coefficient = 0
        for j,h in enumerate(c):
            sizes=c[:j]+((1,h-1) if h>1 else (1,))+c[j+1:]
            coefficient+=len({block_profile(sizes,p) for p in pairs})
        weights={sum(c[j:]) for j in range(len(c))}
        v=[0]*sum(weights)+[coefficient]
        for j in range(1,s+1):
            if j not in weights:
                v=prod_poly(v,[1]+[0]*(j-1)+[-1])
        for i,x in enumerate(v):
            out[i]+=x
    while not out[-1]:
        out.pop()
    return out


def series(limit):
    residual=[0]*(limit+1)
    for s in range(3,7):
        a=numerator(s)
        print("numerator",s,{j:x for j,x in enumerate(a) if x})
        a=a+[0]*(limit+1-len(a))
        for j in range(1,s+1):
            for i in range(j,limit+1):
                a[i]+=a[i-j]
        residual=[x+y for x,y in zip(residual,a)]
    for m in range(3,limit+1):
        c=counts(m+2)
        q=(m-1)**2//4
        d3=sum(len(set(p))**2+len([j for j in set(p) if p.count(j)>1])
               -int(p.count(1)>=2) for p in partitions(m,3))
        assert c[:3]==(2*m-1+q,q+1+(m-2)//2,d3)
        assert c[-1]==c[0]+residual[m]
    print("Series agrees for m=3..",limit)


if __name__=="__main__":
    print("Matrix and flag combinations:",sum(binary(s) for s in range(3,7)))
    series(40)
