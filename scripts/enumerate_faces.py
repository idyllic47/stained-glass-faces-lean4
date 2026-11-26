"""Exact horizontal sweep. An edge x=a+d*y/2 is stored as (a,d)."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from math import gcd


def lines(n):
    return sorted({(a, b-a) for a in range(n+1) for b in range(n+1)}
                  | {(a, -2*a) for a in range(1, n+1)}
                  | {(a, 2*(n-a)) for a in range(n)})


def levels(n):
    # At a crossing y=2h/k, h<=n and k<=4n before reduction.
    return sorted({Q(2*h, k) for h in range(1, n+1)
                   for k in range(2*h+1, 4*n+1) if gcd(h, k) == 1})


def sweep(n, heights, start, end):
    edges = lines(n)
    def positions(y):
        return [2*a*y.denominator + d*y.numerator for a, d in edges]
    xs = positions(start)
    order = sorted(range(len(edges)), key=lambda i: (xs[i], edges[i][1]))
    def point(x, y):
        return Q(x, 2*y.denominator), y
    left = [[point(xs[i], start)] for i in order[:-1]]
    right = [[point(xs[i], start)] for i in order[1:]]
    for y in [*heights, end]:
        xs = positions(y)
        i = 0
        while i < len(order):
            j = i+1
            while j < len(order) and xs[order[i]] == xs[order[j]]:
                j += 1
            if j-i > 1 or y == end:
                p = point(xs[order[i]], y)
                if i:
                    right[i-1].append(p)
                if j < len(order):
                    left[j-1].append(p)
                for g in range(i, j-1):
                    chain = left[g] + [p] + right[g][::-1]
                    if chain[0] == chain[-1]:
                        chain.pop()
                    yield chain
                    left[g], right[g] = [p], [p]
                order[i:j] = reversed(order[i:j])
            i = j
    # Remaining gaps terminate in a horizontal top edge.
    for l, r in zip(left, right):
        if len(l) + len(r) > 2:
            chain = l + r[::-1]
            if chain[0] == chain[-1]:
                chain.pop()
            yield chain


def support(n, p, q):
    x, y = p
    u, v = q
    if y == v:
        return f'y={y}'
    d = 2*(u-x)/(v-y)
    a = x-d*y/2
    assert a.denominator == d.denominator == 1
    if 0 <= a+d <= n:
        return f'C({a},{a+d})'
    return f'L({a})' if d == -2*a else f'R({a})'


def cutters(n, poly):
    # New supports at width n+1. Existing R lines may disappear.
    added = set(lines(n+1)) - set(lines(n))
    for a, d in sorted(added):
        vals = [2*(x-a)-d*y for x,y in poly]
        if min(vals) < 0 < max(vals):
            yield support(n+1, (Q(a), Q(0)), (Q(a)+Q(d,2), Q(1)))


def certify(n, poly):
    assert len(set(poly)) == len(poly)
    assert all(0 <= x <= n and 0 <= y <= 1 for x,y in poly)
    edges = lines(n)
    for i,p in enumerate(poly):
        q = poly[(i+1)%len(poly)]
        def cross(r):
            return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
        assert all(cross(r)<0 for r in poly if r not in (p,q))
        if q[1] == p[1]:
            assert p[1] in (0,1)
        else:
            assert any(all(2*(x-a)==d*y for x,y in (p,q)) for a,d in edges)
    for a,d in edges:
        vals = [2*(x-a)-d*y for x,y in poly]
        assert min(vals)>=0 or max(vals)<=0


def run(n, targeted):
    hs = levels(n)
    bands = [(Q(0),hs,Q(1))]
    if targeted:
        bands = []
        for k in (3,5,7,11):
            if Q(2,k) not in hs:
                continue
            i = hs.index(Q(2,k))
            if i < 4 or i+4 >= len(hs):
                continue
            bands.append((hs[i-4],hs[i-3:i+4],hs[i+4]))
    counts = Counter()
    for start,hs,end in bands:
        for poly in sweep(n,hs,start,end):
            if targeted and any(y in (start,end) for x,y in poly):
                continue
            counts[len(poly)] += 1
            if len(poly)>=7:
                certify(n,poly)
                print(n, 'vertices', ' '.join(f'({x},{y})' for x,y in poly),
                      'supports', ' '.join(support(n,p,poly[(i+1)%len(poly)])
                                           for i,p in enumerate(poly)),
                      'new cuts', ','.join(cutters(n,poly)))
    print(n, 'band interiors' if targeted else 'lower strip', sorted(counts.items()),flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--through', type=int, default=35)
    parser.add_argument('--sample', type=int, default=107)
    parser.add_argument('--width', type=int, action='append', default=[],
                        help='additional full-width enumerations')
    args = parser.parse_args()
    for width in range(1,args.through+1):
        run(width,False)
    for width in args.width:
        run(width,False)
    if args.sample:
        run(args.sample,True)
