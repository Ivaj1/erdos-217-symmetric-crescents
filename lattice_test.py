# Test of completeness (evidence, not part of the proof): every centrally symmetric 8-point set in general position with at most 8 distances
# found by brute force in small lattices must appear, up to equivalence, in the list of 4-vector patterns kept by "sym12 5 1 L".
# Usage: python lattice_test.py L4.txt
import sys, itertools
def canon(ent,nv):
    src=sorted(ent); best=None
    for f in range(0,1<<nv,2):
        name={i:i for i in range(nv)}; e=[]
        for i,j,a,b in src:
            if (f>>i^f>>j)&1: a,b=b,a
            for c in (a,b): name.setdefault(c,len(name))
            e.append((i,j,name[a],name[b]))
        if best is None or e<best: best=e
    return tuple(best)
kept={tuple(eval(l.split(' ',1)[1])) for l in open(sys.argv[1])}
def det3(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def run(t,m,R,cap):
    Q=lambda a,b:a*a+t*a*b+m*b*b
    A=int((4*R)**.5)+2
    vs=sorted((Q(a,b),a,b) for a in range(-A,A+1) for b in range(-A,A+1) if (a>0 or (a==0 and b>0)) and 0<Q(a,b)<=R)
    def gp(ch,v):
        w=v[1:]; P=[(s*a,s*b) for _,a,b in ch for s in (1,-1)]+[(-w[0],-w[1])]
        L=[(x-w[0],y-w[1],Q(x-w[0],y-w[1])) for x,y in P]
        return all(a[0]*b[1]!=a[1]*b[0] for a,b in itertools.combinations(L,2)) and all(det3(*z) for z in itertools.combinations(L,3))
    pats=set(); sets=0
    def rec(ch,D,start):
        nonlocal sets
        if len(ch)==4:
            sets+=1; col={4*v[0]:i for i,v in enumerate(ch)}; e=[]
            for i,j in itertools.combinations(range(4),2):
                p,q=ch[i],ch[j]
                a,b=Q(p[1]+q[1],p[2]+q[2]),Q(p[1]-q[1],p[2]-q[2])
                for x in (a,b): col.setdefault(x,len(col))
                e.append((i,j,col[a],col[b]))
            pats.add(canon(e,4)); return
        for n in range(start,len(vs)):
            v=vs[n]
            if ch and v[0]==ch[-1][0]: continue
            E=D|{4*v[0]}
            for _,a,b in ch: E=E|{Q(a+v[1],b+v[2]),Q(a-v[1],b-v[2])}
            if len(E)<=cap and gp(ch,v): rec(ch+[v],E,n+1)
    rec([],frozenset(),0); return sets,pats
allp=set()
for t,m in [(1,1),(0,1),(0,2),(0,3),(1,2),(1,3),(1,5),(0,5),(0,6),(1,4)]:
    s,p=run(t,m,45,8); miss=p-kept; allp|=p
    print('lattice',(t,m),'sets',s,'patterns',len(p),'missing from the list',len(miss),flush=True)
    if miss: print(list(miss)[:3])
print('patterns in all',len(allp),'missing',len(allp-kept))
