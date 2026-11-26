"""Produce the affine grid-pinch witnesses used by twoColumnResidues.

For n = 6*w+r, all conditions after cancelling the slope 2 are affine
in w. Test the value and slope separately on the whole ray n >= 19.
"""
from itertools import product


def survives(d, o, direction, r):
    return ((d, direction) == (1, -1) and (r == 2 or (r == 4 and o == 0))
            or (d, direction) == (3, 1) and r == 2 and o in (1, 2))


def certificate(d, o, direction, r):
    start = (19-r+5)//6

    def works(test):
        a, b = test(start), test(start+1)
        return all(v >= 0 and w >= v for v, w in zip(a, b))

    def bounds(w, chord, lower):
        n = 6*w+r
        slope, offset, h = chord
        j = slope*w+offset
        i = n-o-j
        v = 3*j+h-(n-o)
        sign = 2*d*j-(n-d)*h
        return i, n-i, v, n-v, j+direction-1, sign if lower else -sign

    chords = sorted(product(range(2, 5), range(-6, 7), range(-2, 7)),
                    key=lambda e: (abs(e[1]), abs(e[2]), e[0]))
    lo = [e for e in chords if works(lambda w: bounds(w, e, True))]
    hi = [e for e in chords if works(lambda w: bounds(w, e, False))]
    for a, b in product(lo, hi):
        def gap(w):
            return ((a[2]-2*direction)*(b[0]*w+b[1]+direction)
                    - (b[2]-2*direction)*(a[0]*w+a[1]+direction),)
        if works(gap):
            return a,b
    raise ValueError((d,o,direction,r))


def cases():
    for d in range(4):
        for o in range(d+1):
            for direction in (-1,1):
                if o == 0 and direction == 1:
                    continue
                for r in range(6):
                    if (r-d)%2 and not survives(d,o,direction,r):
                        yield (d,o,direction,r),certificate(d,o,direction,r)


if __name__ == '__main__':
    data = list(cases())
    for key, pair in data:
        print(key, pair)
    print(len(data), 'affine grid pinches')
