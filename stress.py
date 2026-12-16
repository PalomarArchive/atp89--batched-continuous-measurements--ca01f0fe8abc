"""Small exact-arithmetic tests and counterexamples to weakened arguments."""
from itertools import product
from fractions import Fraction as F
from math import floor, prod
import json

def compositions(n):
    if n==0:
        yield ()
    for i in range(1,n+1):
        for t in compositions(n-i):
            yield (i,*t)

def capacity(d):
    return prod(a+1 for a in d)-1

def common_leaf(x,d):
    if not d:
        return True
    b=len(x)//(d[0]+1)
    groups=[x[i:i+b] for i in range(0,len(x),b)]
    hi,lo=max(x),min(x)
    return any(max(g)==hi and min(g)==lo and common_leaf(g,d[1:]) for g in groups)

def run():
    tested=0
    for n in range(1,21):
        best={}
        for d in compositions(n):
            tested+=1
            r=len(d)
            best[r]=max(best.get(r,0),capacity(d))
        for r,v in best.items():
            q,s=divmod(n,r)
            assert v==(q+1)**(r-s)*(q+2)**s-1
    pairs=0
    for n in range(1,9):
        for d in compositions(n):
            k=capacity(d)
            if k>9: continue
            for x in product((-1,0,1), repeat=k):
                if not any(x): continue
                assert not common_leaf(x+(0,),d)
                pairs+=1
            assert common_leaf((1,)*(k+1),d)
            assert common_leaf((0,)*(k+1),d)
    pts=0
    for d in range(1,6):
        shifts=[F(i,d+1) for i in range(d+1)]
        vals=[j+s for s in shifts for j in (-1,0)]
        for y in product(vals, repeat=d):
            pts+=1
            forbidden={x-floor(x) for x in y}
            assert any(s not in forbidden for s in shifts)
        # One wall from each of just d grids meets at a single point.
        y=tuple(shifts[:-1])
        assert all(any(x==s for x in y) for s in shifts[:-1])
    return dict(schedules=tested, signed_score_cases=pairs, grid_wall_points=pts,
        controls=['missing zero padding permits collision','all scores zero permit collision',
                  'd shifted grids can all miss a point'])
if __name__=='__main__':
    print(json.dumps(run(),indent=2))
