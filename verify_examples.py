# Exact check of the examples (standard library only).  A point is (x, y*sqrt(3)) with x, y = a + b*sqrt(33), a, b rational; |(x,y)|^2 = x^2 + 3 y^2.
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
class K:
    __slots__=('a','b')
    def __init__(s,a,b=0): s.a=F(a); s.b=F(b)
    def __add__(s,o): return K(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return K(s.a-o.a,s.b-o.b)
    def __mul__(s,o): return K(s.a*o.a+33*s.b*o.b,s.a*o.b+s.b*o.a)
    def __neg__(s): return K(-s.a,-s.b)
    def __bool__(s): return bool(s.a or s.b)
    def key(s): return (s.a,s.b)
T=K(3)
def sq(p,q): u,v=p[0]-q[0],p[1]-q[1]; return u*u+T*v*v
def det(m): return m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0])
def report(name,half):
    P=half+[(-x,-y) for x,y in half]
    cnt=Counter(sq(p,q).key() for p,q in combinations(P,2))
    col=sum(not ((q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])) for p,q,r in combinations(P,3))
    con=sum(not det([[q[0]-p[0],q[1]-p[1],q[0]*q[0]+T*q[1]*q[1]-p[0]*p[0]-T*p[1]*p[1]] for q in rest]) for p,*rest in combinations(P,4))
    mult=sorted(cnt.values())
    print(f'{name}: {len(P)} points, {len(cnt)} distances, multiplicities {mult}, collinear triples {col}, concyclic quadruples {con}')
    for k,v in sorted(cnt.items(),key=lambda z:z[1]): print(f'     multiplicity {v}: squared distance {k[0]} + ({k[1]})*sqrt(33)')
    return mult==list(range(1,len(P))) and col==con==0
h=F(1,2)
# triangular lattice: a + b*w has x = a + b/2, y = b/2
L=lambda a,b:(K(a+F(b,2)),K(F(b,2)))
Q=lambda a,b:a*a+a*b+b*b
def search(k,R): # smallest centrally symmetric examples in the triangular lattice
    V=[(a,b) for a in range(-R,R+1) for b in range(-R,R+1) if (a,b)>(0,0)]
    V.sort(key=lambda v:Q(*v))
    for half in combinations(V,k):
        P=list(half)+[(-a,-b) for a,b in half]
        c=Counter(Q(p[0]-q[0],p[1]-q[1]) for p,q in combinations(P,2))
        if sorted(c.values())==list(range(1,2*k)) and report(f'n={2*k}, half {half}',[L(*v) for v in half]): return True
ok=search(2,3) and search(3,4)
p1=(K(h),K(0)); p2=(K(0),K(h))
for e in (1,-1): # the two conjugate 8-point examples
    p3=(K(0,F(e,6)),K(F(-1,3))); p4=(K(F(3,4),F(-e,12)),K(F(5,12),F(e,12)))
    ok=report(f'n=8, sqrt(33) -> {e}*sqrt(33)',[p1,p2,p3,p4]) and ok
print('all examples are crescent configurations:',bool(ok))
# 10 points with 9 distances (not a crescent configuration)
for s in product((1,-1),repeat=4):
    p3=(K(0,F(1,6)),K(F(-1,3))); A=(K(F(3,4),F(-1,12)),K(F(5,12),F(1,12))); B=(K(F(3,4),F(1,12)),K(F(5,12),F(-1,12)))
    B=(K(s[0])*B[0],K(s[1])*B[1]); A=(A[0],A[1])
    P=[p1,p2,p3,A,B]
    if len({sq(p,q).key() for p,q in combinations(P+[(-x,-y) for x,y in P],2)})==9: report('10 points',P); break
