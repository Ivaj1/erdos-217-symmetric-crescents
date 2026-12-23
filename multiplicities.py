import sys
from collections import Counter
C=Counter()
for l in open(sys.argv[1]):
    if 'KEPT' not in l: continue
    h,b=l.split('[',1); nc=int(h.split()[1]); ent=eval('['+b); nv=1+max(e[1] for e in ent)
    m=[0]*nc
    for i,j,x,y in ent: m[x]+=2;m[y]+=2
    for i in range(nv): m[i]+=1
    ok=sorted(m)==list(range(1,2*nv)); C[ok]+=1
    if ok: print(l.strip())
print(C)
