"""Generate exact grid-endpoint certificates on intervals of the fan index A."""
from collections import Counter
from argparse import ArgumentParser


def witnesses(n, k, D, start, stop):
    """Find a lower and upper constraint available for every A in [start,stop]."""
    lo = hi = None
    for j in range(max(0,stop-n,1-D),start+1):
        floor, rem = divmod(2*n*j,k)
        low, high = stop-j,start-j+n
        m = min(high,floor)
        if low <= m and (lo is None or m*(lo[0]+D) > lo[1]*(j+D)):
            lo = (j,m)
        m = max(low,floor+bool(rem))
        if m <= high and (hi is None or m*(hi[0]+D) < hi[1]*(j+D)):
            hi = (j,m)
        if lo and hi and lo[1]*(hi[0]+D) >= hi[1]*(lo[0]+D):
            return lo,hi


def width(n):
    for k in range(3,n-3,2):
        for direction in (-1,1):
            if k==3 and (direction<0 or n>=24):
                continue
            first = k
            if k>=5:
                first = max(k, ((2*n-k)*n*k-2*(2*n+k)**2)//(2*k*k)+1)
            last=n-(direction==1)
            while first<=last:
                pair=witnesses(n,k,direction,first,last)
                if pair:
                    stop=last
                else:
                    lo,hi=first,last
                    pair=witnesses(n,k,direction,first,first)
                    if pair is None:
                        yield k,direction,first,first,None
                        first+=1
                        continue
                    while lo+1<hi:
                        mid=(lo+hi)//2
                        ans=witnesses(n,k,direction,first,mid)
                        if ans:
                            lo,pair=mid,ans
                        else:
                            hi=mid
                    stop=lo
                yield k,direction,first,stop,pair
                first=stop+1


def generate(through):
    lines = []
    count = Counter()
    for n in range(19, through+1):
        rows = {}
        for k, direction, first, stop, pair in width(n):
            if pair is None:
                assert direction == -1 and k*(stop-1) <= 2*n
                pair = ((1,stop-1),(0,0))
                count['zero-column'] += 1
            else:
                count['two-chord'] += 1
            digits = [stop,*pair[0],*pair[1]]
            assert all(0 <= x < 1024 for x in digits)
            code = sum(x << (10*i) for i,x in enumerate(digits))
            rows.setdefault((k,direction),[]).append(code)
        words = []
        for k in range(3,n-3,2):
            for direction in (-1,1):
                group = rows.get((k,direction),[])
                assert len(group)<=8
                words.append(str(sum(code << (50*i) for i,code in enumerate(group))))
        lines += [f'private theorem width{n} : Checked {n} :=',
                  '  ⟨[' + ',\n    '.join(','.join(words[i:i+12]) for i in range(0,len(words),12))
                  + '], by decide +kernel⟩','']

    def tree(lo,hi,indent):
        prefix = ' '*indent
        if hi == lo:
            lines.append(f'{prefix}exact (show n = {lo} by omega) ▸ width{lo}')
        else:
            mid = (lo+hi)//2
            lines.append(f'{prefix}by_cases h{mid} : n ≤ {mid}')
            for bounds in ((lo,mid),(mid+1,hi)):
                lines.append(prefix+'·')
                tree(*bounds,indent+2)

    lines.append(f'private theorem checkedRange (n : Nat) (lo : 19 ≤ n) (hi : n ≤ {through}) : Checked n := by')
    tree(19,through,2)
    return '\n'.join(lines)+'\n',count


if __name__=='__main__':
    from pathlib import Path
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='replace the generated Lean block')
    args=parser.parse_args()
    block,counts=generate(361)
    path=Path(__file__).resolve().parents[1] / 'StainedGlassFaces' / 'FiniteCertificates.lean'
    start='-- BEGIN GENERATED WIDTH CERTIFICATES\n'
    end='-- END GENERATED WIDTH CERTIFICATES'
    source=path.read_text(encoding='utf-8')
    before,rest=source.split(start)
    old,after=rest.split(end)
    if args.write:
        path.write_bytes((before+start+block+end+after).encode('utf-8'))
    elif old!=block:
        raise SystemExit('generated Lean certificate block differs')
    print('widths 19..361',dict(counts))
