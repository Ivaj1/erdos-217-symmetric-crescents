# Exact treatment of the candidate patterns printed by "sym12 4".  Usage: python decide8.py OUTPUT_OF_sym12_4
import sys, itertools
from fractions import Fraction
from sympy import Poly, symbols, gcd, factor_list, Rational, Matrix, QQ
t=symbols('t')
def nullspace(rows,nc):
    a=[[Fraction(x) for x in r] for r in rows]; piv=[]; r=0
    for c in reversed(range(nc)):
        k=next((i for i in range(r,len(a)) if a[i][c]),None)
        if k is None: continue
        a[r],a[k]=a[k],a[r]; a[r]=[x/a[r][c] for x in a[r]]
        for i in range(len(a)):
            if i!=r and a[i][c]: a[i]=[x-a[i][c]*y for x,y in zip(a[i],a[r])]
        piv.append(c); r+=1
    out=[]
    for f in range(nc):
        if f in piv: continue
        v=[Fraction(0)]*nc; v[f]=Fraction(1)
        for i,c in enumerate(piv): v[c]=-a[i][f]
        out.append(v)
    return out
P=lambda e:Poly(e,t,domain=QQ)
def det(M):
    if len(M)==1: return M[0][0]
    return sum(((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M))),P(0))
def treat(ent,nv,nc):
    rows=[]
    for i,j,a,b in ent:
        r=[0]*nc; r[a]+=2; r[b]+=2; r[i]-=1; r[j]-=1; rows.append(r)
    ns=nullspace(rows,nc)
    assert len(ns)<=2, 'dimension'
    # colour c = x[c](t); the remaining projective point (t = infinity) is ns[0] alone
    if len(ns)==1: x=[P(Rational(v.numerator,v.denominator)) for v in ns[0]]; inf=None
    else:
        q=lambda v:Rational(v.numerator,v.denominator)
        x=[P(q(ns[0][c])*t+q(ns[1][c])) for c in range(nc)]; inf=ns[0]
        assert min(inf)<=0 or len(set(inf))<nc, 'point at infinity must be degenerate'
    M=[[None]*nv for _ in range(nv)]; col={}
    for i in range(nv): M[i][i]=x[i]
    for i,j,a,b in ent: M[i][j]=M[j][i]=x[a]-x[b]; col[i,j]=(a,b)
    g=P(0)
    for r in itertools.combinations(range(nv),3):
        for c in itertools.combinations(range(nv),3): g=gcd(g,det([[M[a][b] for b in c] for a in r]))
    pts=[(i,s) for i in range(nv) for s in (1,-1)]
    def D(p,q):
        if p==q: return P(0)
        (i,s),(j,u)=sorted([p,q])
        return x[i] if i==j else x[col[i,j][1 if s==u else 0]]
    def degenerate(f):
        z=lambda e: e.is_zero if f is None else e.rem(f).is_zero
        for a in range(nc):
            for b in range(a):
                if z(x[a]-x[b]): return 'colours %d and %d coincide'%(b,a)
        for T in itertools.combinations(pts,3):
            a,b,c=D(T[0],T[1]),D(T[0],T[2]),D(T[1],T[2])
            if z((a*b+b*c+a*c)*2-a*a-b*b-c*c): return 'collinear %s'%(T,)
        for T in itertools.combinations(pts,4):
            if z(det([[D(p,q) for q in T] for p in T])): return 'concyclic or collinear %s'%(T,)
        return None
    if g.is_zero: 
        w=degenerate(None); return [('whole family',w)] if w else [('whole family','REALISED')]
    res=[]
    for f,_ in g.factor_list()[1]:
        w=degenerate(f)
        if w is None: # no real root t with all colours of one sign?
            good=0
            for iv,_m in f.intervals():
                lo,hi=iv
                for k in range(200):
                    lo,hi=f.refine_root(lo,hi,steps=1) if lo!=hi else (lo,hi)
                    v=[(e.eval(lo),e.eval(hi)) for e in x]
                    if any(a*b<=0 and not (a==b==0) and lo!=hi for a,b in v): continue
                    s={int(bool(a>0))-int(bool(a<0)) for a,_ in v}
                    if s in ({1},{-1}): good+=1
                    break
                else: good+=1
            w='no real root with positive colours' if good==0 else 'REALISED'
        res.append((f.as_expr(),w))
    return res
if __name__=='__main__':
    bad=0
    for l in open(sys.argv[1]):
        if 'KEPT' not in l: continue
        h,b=l.split('[',1); nc=int(h.split()[1]); ent=eval('['+b); nv=1+max(e[1] for e in ent)
        r=treat(ent,nv,nc); bad+=any(w=='REALISED' for _,w in r); print(ent); [print('    ',*z) for z in r]
    print('realised candidates:',bad)
