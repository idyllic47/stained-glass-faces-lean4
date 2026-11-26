"""Exact parametric fan-corner checker for 2n=t*k+s, A=n-offset.

Every traced integer is affine in the nonnegative progression index. A sign
test records the first index where that sign can change. The final pass on
each progression checks its entire infinite tail. See paper/stained_glass_faces.tex for coverage.
"""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from math import lcm


@dataclass(frozen=True)
class Aff:
    value: int
    step: int = 0

    def __add__(self, other):
        if isinstance(other, int):
            return Aff(self.value + other, self.step)
        return Aff(self.value + other.value, self.step + other.step)

    __radd__ = __add__

    def __neg__(self):
        return Aff(-self.value, -self.step)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, scale):
        assert isinstance(scale, int)
        return Aff(self.value * scale, self.step * scale)

    __rmul__ = __mul__

    def __floordiv__(self, scale):
        assert self.step % scale == 0
        return Aff(self.value // scale, self.step // scale)


class Trace:
    def __init__(self):
        self.next = None

    def sign(self, a):
        v, step = a.value, a.step
        if step and v * step <= 0:
            change = max(1, (abs(v) + abs(step) - 1) // abs(step))
            if self.next is None or change < self.next:
                self.next = change
        return (v > 0) - (v < 0)

    def lesser(self, a, b):
        return a if self.sign(a-b) <= 0 else b

    def greater(self, a, b):
        return a if self.sign(a-b) >= 0 else b

    def cmp_ratio(self, a, b):
        # Each numerator is constant and each denominator is positive.
        return self.sign(a[0]*b[1] - b[0]*a[1])


def active(trace, lines, t, lower):
    count = 0
    for i, (b, m) in enumerate(lines):
        # On this line x=m*y-b. Require strict dominance for 0<x<t.
        lo, hi = (b, m), (t+b, m)
        for j, (c, d) in enumerate(lines):
            if i == j:
                continue
            # lower requires (d-m)*y > c-b; upper reverses it.
            coeff = d-m if lower else m-d
            rhs = c-b if lower else b-c
            sign = trace.sign(coeff)
            if sign == 0:
                if rhs > 0 or (rhs == 0 and j < i):
                    break
            elif sign > 0:
                bound = (rhs, coeff)
                if trace.cmp_ratio(bound, lo) > 0:
                    lo = bound
            else:
                bound = (-rhs, -coeff)
                if trace.cmp_ratio(bound, hi) < 0:
                    hi = bound
            if trace.cmp_ratio(lo, hi) >= 0:
                break
        else:
            count += 1
    return count


def classify(trace, k, t, s, offset, direction):
    n = (t*k+s)//2
    A = n-offset
    bfan = A-k
    if trace.sign(bfan) < 0 or (direction == 1 and offset == 0):
        return 0
    lower = [(-direction*s, 2*n)]
    upper = []
    if trace.sign(bfan-direction) >= 0 and trace.sign(n-bfan+direction) > 0:
        upper.append((t-direction*s, 2*n))
    # j=A-i, m=t*j+h. The grid inequalities at both endpoints
    # give one integer interval. Split at s*j=k*h (corner contact).
    limit = abs(s)+4*t
    for h in range(-limit, limit+1):
        jmin = trace.greater(A-n, (A-h+t)//(t+1))
        jmax = trace.lesser(A, (A+n-h)//(t+1))
        if trace.sign(jmax-jmin) < 0:
            continue
        if s == 0:
            if h == 0:
                return 0
            groups = [(jmin, jmax)]
        else:
            root = (h*k)//s
            if (trace.sign(s*root-h*k) == 0 and trace.sign(root-jmin) >= 0
                    and trace.sign(jmax-root) >= 0):
                return 0
            groups = [(jmin, trace.lesser(jmax, root)),
                      (trace.greater(jmin, root+1), jmax)]
        for first, last in groups:
            size = trace.sign(last-first)
            if size < 0:
                continue
            side = trace.sign(direction*(s*first-h*k))
            assert side
            target = upper if side > 0 else lower
            for j in ([first, last] if size else [first]):
                m = t*j+h
                assert trace.sign(m) > 0
                target.append((-direction*h, m))
    assert upper
    lo = (t+lower[0][0], lower[0][1])
    hi = (t+upper[0][0], upper[0][1])
    for b, m in lower[1:]:
        if trace.cmp_ratio((t+b, m), lo) > 0:
            lo = (t+b, m)
    for b, m in upper[1:]:
        if trace.cmp_ratio((t+b, m), hi) < 0:
            hi = (t+b, m)
    if trace.cmp_ratio(lo, hi) >= 0:
        return 0
    return 2 + active(trace, lower, t, True) + active(trace, upper, t, False)


def verify(widths, cross_check=False):
    if cross_check:
        from fan_corners import corner
    totals = Counter()
    sample = {n: Counter() for n in widths}
    for t in (2, 3):
        for s in range(-6, 7):
            if (t+s) % 2 or (t == 2 and s < 0):
                continue
            period = lcm(2*(t+1), abs(s) or 1)
            first = max(1, (724-s+t-1)//t)
            first += (1-first) % 2
            for k0 in range(first, first+period, 2):
                for offset in range(s//2+1 if t == 2 else 32):
                    for direction in (-1, 1):
                        k = k0
                        while True:
                            trace = Trace()
                            sides = classify(trace, Aff(k, period), t, s, offset, direction)
                            if sides >= 7:
                                raise ValueError((t, s, k, offset, direction, sides))
                            totals['intervals'] += 1
                            for n, counts in sample.items():
                                delta = 2*n-s-t*k
                                if delta >= 0 and delta % (t*period) == 0:
                                    if trace.next is None or delta//(t*period) < trace.next:
                                        counts[sides] += 1
                                        if cross_check:
                                            A = n-offset
                                            height = (2*n-s)//t
                                            valid = 1 <= A-(direction == -1) < n and height <= A
                                            expected = corner(n, A, A-height, direction) if valid else 0
                                            if expected != sides:
                                                raise ValueError((n, A, height, direction, expected, sides))
                            if trace.next is None:
                                totals['tails'] += 1
                                break
                            k += period*trace.next
    print(dict(totals))
    for n, counts in sample.items():
        print(n, 'large-k parameter cases', sorted(counts.items()))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('widths', nargs='*', type=int, default=[500, 1000, 10000])
    parser.add_argument('--cross-check', action='store_true',
                        help='also compare each requested width with the original envelope code')
    args = parser.parse_args()
    verify(args.widths, args.cross_check)
