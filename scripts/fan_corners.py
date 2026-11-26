"""Search all chambers spanning two adjacent L rays and incident to an R ray.
Work in X=x/(1-y), U=y/(2-2*y).  See paper/stained_glass_faces.tex for the corner reduction.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q


def pieces(lines, upper):
    # Increasing slope order for the maximum of affine functions.
    best = {}
    for intercept, slope, den in lines:
        b = Q(-intercept if upper else intercept, den)
        m = Q(-slope if upper else slope, den)
        best[m] = max(best.get(m,b), b)
    stack = []
    for m,b in sorted(best.items()):
        while stack:
            last_m,last_b,start = stack[-1]
            cut = (last_b-b)/(m-last_m)
            if start is None or cut > start:
                break
            stack.pop()
        stack.append((m,b,cut if stack else None))
    return sum((i == 0 or start < 1) and
               (i+1 == len(stack) or stack[i+1][2] > 0)
               for i,(_,_,start) in enumerate(stack))


def corner(n, A, b, direction):
    k = A-b
    if k <= 0:
        return 0
    lower = [(0,0,1)]
    upper = []
    if 0 <= b-direction < n:
        upper.append((1,0,1))
    # U>0. In the positive direction it holds throughout this quadrant.
    if direction == -1:
        upper.append((k,-1,1))
    lo_num,lo_den = 0,1
    hi = min((h+s for h,s,d in upper), default=None)
    hi_num,hi_den = hi,1
    for m in range(1,2*n+1):
        value = 2*n*A-m*k
        a0,rem = divmod(value,2*n)
        small,big = max(0,m-n),min(n,m)
        if rem == 0 and small <= a0 <= big:
            return 0
        for a in (min(big,a0), max(small,a0+1)):
            if not small <= a <= big:
                continue
            intercept = direction*(value-2*n*a)
            line = intercept,2*n-m,m
            end = intercept+2*n-m
            if intercept < 0:
                lower.append(line)
                if end*lo_den > lo_num*m:
                    lo_num,lo_den = end,m
            else:
                upper.append(line)
                if hi_num is None or end*hi_den < hi_num*m:
                    hi_num,hi_den = end,m
        if hi_num is not None and lo_num*hi_den >= hi_num*lo_den:
            return 0
    assert upper
    return 2 + pieces(lower,False) + pieces(upper,True)


def symmetric_cut(n, k, direction):
    """A symmetric grid pair meeting between the two required heights."""
    if k % 2 == 0:
        return True
    low, high = sorted((k, k+direction))
    for den in range(1, k//3+1):
        num = (low*den+n-1)//n
        if num % 2 == 0:
            num += 1
        if num <= den and n*num <= high*den:
            return True
    return False


def search(n, sieve=False):
    counts = Counter()
    large = set()
    excluded = {(k,d) for k in range(1,n+1) for d in (-1,1)
                if sieve and symmetric_cut(n,k,d)}
    for a in range(1,n):
        for direction,A in [(1,a),(-1,a+1)]:
            for b in range(A):
                if (A-b,direction) in excluded:
                    continue
                sides = corner(n,A,b,direction)
                if sides:
                    counts[sides] += 1
                if sides>=7:
                    large.add((a,A,b,direction,sides))
    print(n,'corner incidences',sorted(counts.items()),'exceptional',sorted(large),flush=True)
    return large


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--sieve',action='store_true',
                        help='exclude corners using symmetric pairs of grid chords')
    parser.add_argument('--through',type=int,default=0)
    parser.add_argument('widths',type=int,nargs='*')
    args = parser.parse_args()
    widths = [*range(1,args.through+1), *args.widths]
    for n in widths or [*range(1,36),107,200]:
        search(n,args.sieve)
