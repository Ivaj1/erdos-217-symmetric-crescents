# Independent exact decision of 8-point patterns (4 vectors) in coordinates: p0=(1,0), p1=(a1,b1) b1>0, p2, p3.
# Equalities of the pattern -> polynomial system; Groebner basis (lex); all complex solutions; real ones checked exactly.
import sys, ast, itertools, time
from sympy import symbols, groebner, Poly, QQ, sqrt, nsimplify, simplify, minimal_polynomial, solve_poly_system, S
a1,b1,a2,b2,a3,b3=X=symbols('a1 b1 a2 b2 a3 b3')
P=[(S(1),S(0)),(a1,b1),(a2,b2),(a3,b3)]
def n2(u): return u[0]**2+u[1]**2
def pr(v): return [(i,j) for j in range(1,v) for i in range(j)]
for l in open(sys.argv[1]):
    if not l.startswith('KEPT4 '): continue
    e=ast.literal_eval(l.split(' ',1)[1]); t0=time.time()
    val={}
    for i in range(4): val.setdefault(i,[]).append(4*n2(P[i]))
    for k,(i,j) in enumerate(pr(4)):
        p,q=e[k]
        val.setdefault(p,[]).append(n2((P[i][0]+P[j][0],P[i][1]+P[j][1])))
        val.setdefault(q,[]).append(n2((P[i][0]-P[j][0],P[i][1]-P[j][1])))
    eqs=[ (w-ws[0]).expand() for ws in val.values() for w in ws[1:]]
    sols=solve_poly_system(eqs,*X)
    good=[]
    for s in sols:
        d=dict(zip(X,s))
        if not all(x.is_real for x in s): continue
        if not (d[b1]>0): continue
        pts=[(sx.subs(d),sy.subs(d)) for sx,sy in P]; pts=[(simplify(x),simplify(y)) for x,y in pts]
        allp=pts+[(-x,-y) for x,y in pts]
        vals=[simplify(n2((p[0]-q[0],p[1]-q[1]))) for p,q in itertools.combinations(allp,2)]
        cls={}
        for vv in vals:
            for c in cls:
                if simplify(vv-c)==0: cls[c]+=1; break
            else: cls[vv]=1
        col=sum(simplify((q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]))==0 for p,q,r in itertools.combinations(allp,3))
        from sympy import Matrix
        con=sum(simplify(Matrix([[x,y,x*x+y*y,1] for x,y in T]).det())==0 for T in itertools.combinations(allp,4))
        lens=[simplify(n2(p)) for p in pts]
        order=all(simplify(lens[i+1]-lens[i])>0 for i in range(3))
        good.append((s, sorted(cls.values()), col, con, order))
    print(e, 'solutions', len(sols), 'real with b1>0:', len(good), 'time %.1fs'%(time.time()-t0))
    for g in good: print('    ', g[0], 'mult', g[1], 'collinear', g[2], 'concyclic', g[3], 'length order ok', g[4], 'CRESCENT' if g[1]==list(range(1,8)) and g[2]==0 and g[3]==0 and g[4] else '')
