// Centrally symmetric sets of 2m points in general position with at most 2m-1 distances: exhaustive exact search.
// Integers only (checked arithmetic).  Build: rustc --edition 2021 -O -C overflow-checks=on sym12.rs      Run: sym12 m [threads] [prefix of files for the lists of kept patterns [all]]
// The method and its proof of completeness are in PROOF.md; the names below follow that file.
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool,AtomicUsize,Ordering};
static ALL:AtomicBool=AtomicBool::new(false); // true: do not use the multiplicities (finds all sets with at most 2m-1 distances)
use std::sync::Mutex;
const MC:usize=11;            // max number of colours
const MK:usize=5;             // max number of simplex vertices (patterns with more free parameters are kept, not decided)
const LIM:i64=1<<27;          // vertices with larger entries are not subdivided further (piece is kept as unresolved)
type V=[i64;MC];              // value of every colour
type Ent=(usize,usize,usize,usize); // (i,j,a,b), i<j : |p_i+p_j|^2 = colour a, |p_i-p_j|^2 = colour b
type Simp=([V;MK],usize);
fn gcd(a:i64,b:i64)->i64{let(mut a,mut b)=(a.abs(),b.abs());while b!=0{let t=a%b;a=b;b=t}a}
fn norm(v:&mut V){let mut h=0;for x in v.iter(){h=gcd(h,*x)}if h>1{for x in v.iter_mut(){*x/=h}}}

// integer basis of the solution space of 2a+2b=s_i+s_j (all entries); one vector per free colour, positive there, zero at the other free colours
fn nullspace(ent:&[Ent],nc:usize)->Vec<V>{
  let nr=ent.len();let mut a=[[0i64;MC];16];
  for (r,&(i,j,x,y)) in ent.iter().enumerate(){a[r][x]+=2;a[r][y]+=2;a[r][i]-=1;a[r][j]-=1}
  let mut piv=[99usize;16];let mut row=0;
  for c in (0..nc).rev(){if row==nr{break}
    if let Some(r)=(row..nr).find(|&r|a[r][c]!=0){a.swap(r,row);
      for r in 0..nr{if r!=row&&a[r][c]!=0{let(f,g)=(a[row][c],a[r][c]);for x in 0..nc{a[r][x]=a[r][x]*f-a[row][x]*g}norm(&mut a[r])}}
      piv[row]=c;row+=1}}
  let mut out=vec![];
  for f in 0..nc{if piv[..row].contains(&f){continue}
    let mut l:i64=1;for r in 0..row{let p=a[r][piv[r]];l=l/gcd(l,p)*p.abs()}
    let mut v=[0i64;MC];v[f]=l;for r in 0..row{v[piv[r]]=-a[r][f]*(l/a[r][piv[r]])}
    norm(&mut v);out.push(v)}
  out}

// from: only minors and triangles that use a vector with index >= from are tested (0 = all)
struct Prob{nv:usize,nc:usize,ent:Vec<Ent>,have:[[bool;6];6],known:u32,from:usize,lin:Vec<([usize;4],[i64;4])>}
fn prob(nv:usize,nc:usize,ent:&[Ent])->Prob{
  let mut have=[[false;6];6];for i in 0..nv{have[i][i]=true}
  let mut lin=vec![];
  for i in 0..nv-1{lin.push(([i+1,i,0,0],[1,-1,0,0]))}
  for &(i,j,a,b) in ent{have[i][j]=true;have[j][i]=true;
    for c in [a,b]{lin.push(([j,c,0,0],[1,-1,0,0]))}
    for s in [4,-4]{lin.push(([i,j,a,b],[4,1,s,-s]));lin.push(([i,j,a,b],[1,4,s,-s]))}}
  Prob{nv,nc,ent:ent.to_vec(),have,known:(1u32<<nc)-1,from:0,lin}}

// sign pattern of a coefficient list: 0 all zero, 1 all >=0, -1 all <=0, 2 mixed
fn sg<T:PartialOrd+Default>(c:&[T])->i32{let z=T::default();let(mut p,mut n)=(false,false);for x in c{if *x>z{p=true}else if *x<z{n=true}}if p&&n{2}else if p{1}else if n{-1}else{0}}
fn split(s:&Simp,i:usize,j:usize,a:i64,b:i64)->Option<[Simp;3]>{ // W = b V_i + a V_j replaces V_i ; replaces V_j ; the common face
  if a<=0||b<=0{return None} // W must lie inside the piece; without a valid cut the piece is kept
  let mut w=[0i64;MC];for t in 0..MC{let q=(s.0[i][t] as i128)*(b as i128)+(s.0[j][t] as i128)*(a as i128);w[t]=i64::try_from(q).ok()?}
  norm(&mut w);if w.iter().any(|x|x.abs()>LIM){return None}
  let mut x=*s;x.0[i]=w;let mut y=*s;y.0[j]=w;let mut z:Simp=([[0;MC];MK],0);
  for t in 0..s.1{if t!=i&&t!=j{z.0[z.1]=s.0[t];z.1+=1}}z.0[z.1]=w;z.1+=1;Some([x,y,z])}

// Step L: cut the open simplex by the strict linear inequalities; the open pieces handed to f cover the part on which all of them hold.
// The search stops when f returns true (then clip returns true).  The cut is made for an inequality that is positive at as few vertices as possible (this choice only affects speed);
// a cut whose new vertex would exceed LIM is not made (the piece is then kept whole, which is allowed: pieces may be too large, never too small).
fn clip(p:&Prob,s:Simp,f:&mut dyn FnMut(Simp)->bool)->bool{
  let k=s.1;let mut best:Option<(i64,[Simp;3])>=None;
  for h in 0..p.nc+p.lin.len(){
    let mut v=[0i64;MK];
    for t in 0..k{v[t]=if h<p.nc{s.0[t][h]}else{let(c,w)=&p.lin[h-p.nc];(0..4).map(|q|w[q]*s.0[t][c[q]]).sum()}}
    match sg(&v[..k]){0|-1=>return false,2=>{let np=(0..k).filter(|&t|v[t]>0).count() as i64;
      for i in 0..k{for j in 0..k{if v[i]>0&&v[j]<0{if let Some(q)=split(&s,i,j,v[i],-v[j]){
        let h=np*1000+size(&q[0].0[i]).min(999);if best.as_ref().map_or(true,|z|h<z.0){best=Some((h,q))}}}}}},_=>{}}}
  match best{None=>f(s),Some((_,q))=>q.into_iter().any(|x|clip(p,x,f))}}
fn size(v:&V)->i64{v.iter().map(|x|x.abs()).max().unwrap()}

// quadratic and cubic forms in the MK barycentric coordinates, by coefficient list
const N2:usize=MK*(MK+1)/2;const N3:usize=MK*(MK+1)*(MK+2)/6;
const IDX:([[usize;MK];MK],[[usize;MK];N2])=index();
const fn index()->([[usize;MK];MK],[[usize;MK];N2]){ // monomials x<=y and x<=y<=z numbered lexicographically
  let mut q=[[0;MK];MK];let mut id=[[[0usize;MK];MK];MK];let(mut m,mut n)=(0,0);
  let mut x=0;while x<MK{let mut y=x;while y<MK{q[x][y]=m;q[y][x]=m;m+=1;let mut z=y;while z<MK{
    id[x][y][z]=n;id[x][z][y]=n;id[y][x][z]=n;id[y][z][x]=n;id[z][x][y]=n;id[z][y][x]=n;n+=1;z+=1}y+=1}x+=1}
  let mut r=[[0usize;MK];N2];let mut i=0;while i<MK{let mut j=i;while j<MK{let mut t=0;while t<MK{r[q[i][j]][t]=id[i][j][t];t+=1}j+=1}i+=1}(q,r)}
trait Num:Copy+PartialOrd+Default+std::ops::Add<Output=Self>+std::ops::Sub<Output=Self>+std::ops::Mul<Output=Self>+From<i64>{}
impl Num for i64{} impl Num for i128{}
fn quad<N:Num>(k:usize,a:&[N;MK],b:&[N;MK])->[N;N2]{let mut r=[N::default();N2];for i in 0..k{for j in 0..k{let x=IDX.0[i][j];r[x]=r[x]+a[i]*b[j]}}r}
fn cub<N:Num>(k:usize,q:&[N;N2],l:&[N;MK],r:&mut [N;N3]){
  for i in 0..k{for j in i..k{let n=IDX.0[i][j];let v=q[n];if v!=N::default(){for t in 0..k{let x=IDX.1[n][t];r[x]=r[x]+v*l[t]}}}}}
#[derive(PartialEq,Clone,Copy)] enum T{Void,Open,Zero}
// Step Q: Void if some required strict quadratic is <=0, some colour difference vanishes, or some 3x3 minor has a strict sign on the open simplex.
#[derive(Clone)] struct Cfg{cap:u64,md:usize}
fn test(p:&Prob,s:&Simp)->T{let mut mx=0;for t in 0..s.1{for c in 0..p.nc{mx=mx.max(s.0[t][c].abs())}}
  if mx<=1<<17{tst::<i64>(p,s)}else if mx<=1<<37{tst::<i128>(p,s)}else{T::Open}}
fn tst<N:Num>(p:&Prob,s:&Simp)->T{
  let k=s.1;let n=p.nv;let z=N::default();
  for a in 0..p.nc{for b in 0..a{if p.known>>a&p.known>>b&1==1&&(0..k).all(|t|s.0[t][a]==s.0[t][b]){return T::Void}}}
  let mut m=[[[z;MK];6];6];
  for i in 0..n{for t in 0..k{m[i][i][t]=N::from(s.0[t][i])}}
  for &(i,j,a,b) in &p.ent{for t in 0..k{let g=N::from(s.0[t][a]-s.0[t][b]);m[i][j][t]=g;m[j][i][t]=g}}
  for &(i,j,_,_) in &p.ent{if j<p.from||!p.have[i][j]{continue}let mut q=quad(k,&m[i][i],&m[j][j]);let r=quad(k,&m[i][j],&m[i][j]);for x in 0..N2{q[x]=q[x]-r[x]}
    if sg(&q)<=0{return T::Void}}
  let mut tr=[[0usize;3];20];let mut nt=0;for a in 0..n{for b in a+1..n{for c in b+1..n{tr[nt]=[a,b,c];nt+=1}}}
  let mut zero=true;
  for d in 0..nt{for x in 0..nt-d{let(r,c)=(tr[x],tr[x+d]);if r[2].max(c[2])<p.from{continue}
    if r.iter().any(|&a|c.iter().any(|&b|!p.have[a][b])){zero=false;continue}
    let mut e=[z;N3];
    for t in 0..3{let(c1,c2)=((t+1)%3,(t+2)%3);let mut q=quad(k,&m[r[1]][c[c1]],&m[r[2]][c[c2]]);let q2=quad(k,&m[r[1]][c[c2]],&m[r[2]][c[c1]]);
      for y in 0..N2{q[y]=q[y]-q2[y]}cub(k,&q,&m[r[0]][c[t]],&mut e)}
    match sg(&e){1|-1=>return T::Void,2=>zero=false,_=>{}}}}
  // no three points collinear: 4xy-(x+y-z)^2 > 0 for the squared sides x,y,z of the triangle p_i, e p_j, d p_k
  let mut col=[[usize::MAX;6];6];for &(i,j,a,b) in &p.ent{col[i][j]=b;col[j][i]=a} // col[i][j] (i<j): minus colour, col[j][i]: plus colour
  for q in &tr[..nt]{let(i,j,l)=(q[0],q[1],q[2]);if l<p.from||!(p.have[i][j]&&p.have[i][l]&&p.have[j][l]){continue}
    for e in 0..2{for d in 0..2{let c=[if e==0{col[i][j]}else{col[j][i]},if d==0{col[i][l]}else{col[l][i]},if e==d{col[j][l]}else{col[l][j]}];
      let mut f=[[z;MK];3];for u in 0..3{for t in 0..k{f[u][t]=N::from(s.0[t][c[u]])}}
      let mut g=[z;MK];let mut f4=[z;MK];for t in 0..k{g[t]=f[0][t]+f[1][t]-f[2][t];f4[t]=N::from(4)*f[0][t]}
      let mut h=quad(k,&f4,&f[1]);let r=quad(k,&g,&g);for x in 0..N2{h[x]=h[x]-r[x]}
      if sg(&h)<=0{return T::Void}}}}
  if zero{T::Zero}else{T::Open}}

// how to cut an undecided piece (affects speed only): alternately along a set where two colours agree and at the midpoint of the longest edge.
// None: every cut would need entries above LIM.
fn choose(p:&Prob,s:&Simp,depth:usize)->Option<[Simp;3]>{
  let k=s.1;let mut best:Option<(i64,[Simp;3])>=None;
  if depth%2==0{for a in 0..p.nc{for b in 0..a{let d=|t:usize|s.0[t][a]-s.0[t][b];
    for i in 0..k{for j in 0..k{if d(i)>0&&d(j)<0{if let Some(q)=split(s,i,j,d(i),-d(j)){let h=size(&q[0].0[i]);if best.as_ref().map_or(true,|z|h<z.0){best=Some((h,q))}}}}}}}}
  if let Some((_,q))=best{return Some(q)}
  let sm:Vec<i64>=(0..k).map(|i|s.0[i].iter().sum()).collect();let mut e=(-1i128,1,0);
  for i in 0..k{for j in 0..i{let d=(0..p.nc).map(|c|(s.0[i][c] as i128*sm[j] as i128-s.0[j][c] as i128*sm[i] as i128).abs()).sum::<i128>()*1000000/(sm[i] as i128*sm[j] as i128).max(1);if d>e.0{e=(d,i,j)}}}
  let g=gcd(sm[e.1],sm[e.2]).max(1);split(s,e.1,e.2,sm[e.1]/g,sm[e.2]/g)}
// true if the piece may contain a realisation, false if it certainly does not
fn alive(p:&Prob,s:&Simp,depth:usize,c:&Cfg,nodes:&mut u64)->bool{
  *nodes+=1;
  match test(p,s){T::Void=>return false,T::Zero=>return true,_=>{}}
  if s.1==1||depth>=c.md||*nodes>c.cap{return true}
  match choose(p,s,depth){None=>true,Some(q)=>q.iter().any(|x|alive(p,x,depth+1,c,nodes))}}
// the same search without early exit: collects open pieces that together contain every realisation
fn collect(p:&Prob,s:&Simp,depth:usize,c:&Cfg,nodes:&mut u64,out:&mut Vec<Simp>){
  *nodes+=1;
  match test(p,s){T::Void=>return,T::Zero=>{out.push(*s);return},_=>{}}
  if s.1==1||depth>=c.md||*nodes>c.cap{out.push(*s);return}
  match choose(p,s,depth){None=>out.push(*s),Some(q)=>for x in &q{collect(p,x,depth+1,c,nodes,out)}}}

// combinatorial conditions: at most 3 points at the same distance from a point; at most one p_j orthogonal to p_i; at most 2 points equidistant from two points
fn comb(ent:&[Ent],nv:usize,nc:usize)->bool{
  let mut deg=[[0u8;MC];6];let mut orth=[0u8;6];for i in 0..nv{deg[i][i]=1}
  for &(i,j,a,b) in ent{for v in [i,j]{for c in [a,b]{deg[v][c]+=1;if deg[v][c]>3{return false}}if a==b{orth[v]+=1;if orth[v]>1{return false}}}}
  let _=nc;true}
// Multiplicities: in a crescent configuration with 2m points the numbers of occurrences as D+- are 0,...,m-1 (in some order) for the S-colours and 1,...,m-1 for
// the others.  They can only grow when vectors are added, so sorted decreasingly the i-th one (i = 0, 1, ...) is at most m-1-i in every sub-pattern.
fn mult(ent:&[Ent],nv:usize,nc:usize,m:usize)->bool{
  if ALL.load(Ordering::Relaxed){return true}
  let mut c=[0usize;MC];for &(_,_,a,b) in ent{c[a]+=1;c[b]+=1}
  let ok=|v:&[usize]|{let mut s=v.to_vec();s.sort();s.reverse();s.iter().enumerate().all(|(i,&x)|x+i<=m-1)};ok(&c[..nv])&&ok(&c[nv..nc])}

fn realisable(ent:&[Ent],nv:usize,nc:usize,c:&Cfg,flips:&[usize],stat:&mut [u64;4])->Vec<Vec<Ent>>{ // flips: entries whose orientation is free
  let ns=nullspace(ent,nc);let k=ns.len();stat[0]+=1;let mut res=vec![];
  if k==0{return res}
  if k==1{let v=&ns[0];if (0..nc).any(|x|v[x]<=0)||(1..nv).any(|i|v[i]<=v[i-1]){return res}}
  if k>MK{return orient(ent,flips)}
  let mut s:Simp=([[0;MC];MK],k);for t in 0..k{s.0[t]=ns[t]}
  let p=prob(nv,nc,ent);let mut pcs=vec![];
  if s.0.iter().any(|v|v.iter().any(|x|x.abs()>LIM)){return orient(ent,flips)}
  if flips.is_empty(){ // one orientation: stop at the first piece that may contain a realisation
    return if clip(&p,s,&mut |x|alive(&p,&x,0,c,&mut 0)){vec![ent.to_vec()]}else{res}}
  clip(&p,s,&mut |x|{pcs.push(x);false});
  if pcs.is_empty(){return res}
  stat[1]+=1;
  for o in orient(ent,flips){let q=prob(nv,nc,&o);stat[2]+=1;let mut keep=false;
    for x in &pcs{let mut nodes=0;let r=alive(&q,x,0,c,&mut nodes);stat[3]+=nodes;if r{keep=true;break}}
    if keep{res.push(o)}}
  res}
fn orient(ent:&[Ent],flips:&[usize])->Vec<Vec<Ent>>{let mut r=vec![ent.to_vec()];
  for &f in flips{if ent[f].2!=ent[f].3{for x in 0..r.len(){let mut y=r[x].clone();let e=y[f];y[f]=(e.0,e.1,e.3,e.2);r.push(y)}}}r}

// ---- four vectors, at most 4+k colours ----
const PAIRS:[(usize,usize);6]=[(0,1),(0,2),(1,2),(0,3),(1,3),(2,3)];
struct G4<'a>{k:usize,stop:usize,f:&'a mut dyn FnMut(&Vec<Ent>,usize,u32)}
fn gen4(g:&mut G4,ent:&mut Vec<Ent>,nc:usize,twin:u32){
  if !comb(ent,4,nc)||!mult(ent,4,nc,g.k+1){return}
  let p=ent.len();if p==g.stop{(g.f)(ent,nc,twin);return}
  let(i,j)=PAIRS[p];let top=4+g.k;
  let cand:Vec<usize>=(0..j).chain(4..nc).collect();
  let second=|c:usize|twin>>c&1==1; // c is the second colour of a pair of colours that were introduced together and have been used only together
  for x in 0..cand.len(){let a=cand[x];
    for &b in &cand[x..]{let mut tw=twin;
      if !(b==a+1&&second(b)){if second(a)||second(b){continue}tw&=!(1<<(a+1));tw&=!(1<<(b+1))}
      ent.push((i,j,a,b));gen4(g,ent,nc,tw);ent.pop();}
    if nc<top&&!second(a){ent.push((i,j,a,nc));gen4(g,ent,nc+1,twin&!(1<<(a+1)));ent.pop();}}
  if nc<top{ent.push((i,j,nc,nc));gen4(g,ent,nc+1,twin);ent.pop();}
  if nc+1<top{ent.push((i,j,nc,nc+1));gen4(g,ent,nc+2,twin|1<<(nc+1));ent.pop();}}

// ---- adding a vector ----
// State: entries so far, the colours whose values are known linear functions on the pieces, and pieces covering all realisations of the old vectors.
struct Ex<'a>{kmax:usize,found:&'a mut BTreeMap<Vec<Ent>,usize>,stat:[u64;4]}
// the problem restricted to the entries all of whose colours are known
fn prob_known(ent:&[Ent],nv:usize,nc:usize,known:u32)->Prob{let mut p=prob(nv,nc,ent);p.known=known;let kn=|c:usize|known>>c&1==1;
  for &(i,j,a,b) in ent{let h=kn(i)&&kn(j)&&kn(a)&&kn(b);p.have[i][j]=h;p.have[j][i]=h}
  for i in 0..nv{p.have[i][i]=kn(i)}p}
fn propagate(ent:&[Ent],nv:usize,nc:usize,known:&mut u32,done:&mut u32,cons:&mut bool,pcs:&mut Vec<Simp>)->bool{
  loop{let mut change=false;
    for (n,&(i,j,a,b)) in ent.iter().enumerate(){if *done>>n&1==1{continue}
      let mut co=[0i64;MC];co[a]+=2;co[b]+=2;co[i]-=1;co[j]-=1;
      let un:Vec<usize>=(0..nc).filter(|&c|co[c]!=0&&*known>>c&1==0).collect();
      if un.len()>1{continue}
      *done|=1<<n;change=true;
      if un.is_empty(){*cons=true;pcs.retain(|s|{let mut v=[0i64;MK];for t in 0..s.1{v[t]=(0..nc).map(|c|co[c]*s.0[t][c]).sum()}let g=sg(&v[..s.1]);g==0||g==2})}
      else{let u=un[0];let q=co[u];*known|=1<<u;
        for s in pcs.iter_mut(){for t in 0..s.1{let r:i64=(0..nc).filter(|&c|c!=u).map(|c|co[c]*s.0[t][c]).sum();
          for c in 0..MC{s.0[t][c]*=q.abs()}s.0[t][u]=-r*q.signum();norm(&mut s.0[t])}}}
      if pcs.is_empty(){return false}}
    if !change{break}}
  // strict conditions among the known colours, then the quadratic and cubic ones
  let mut p=prob_known(ent,nv,nc,*known);p.from=nv-1;let kn=|c:usize|*known>>c&1==1;
  let lin:Vec<_>=p.lin.iter().filter(|(c,w)|(0..4).all(|q|w[q]==0||kn(c[q]))).cloned().collect();
  pcs.retain(|s|{for c in 0..nc{if kn(c)&&(0..s.1).all(|t|s.0[t][c]<=0){return false}}
    for (c,w) in &lin{if (0..s.1).all(|t|(0..4).map(|q|w[q]*s.0[t][c[q]]).sum::<i64>()<=0){return false}}
    test(&p,s)!=T::Void});
  !pcs.is_empty()}
fn grow(x:&mut Ex,ent:&mut Vec<Ent>,nv:usize,nc:usize,todo:&[(usize,usize)],first:bool,known:u32,done:u32,pcs:&Vec<Simp>){
  if !comb(ent,nv,nc)||!mult(ent,nv,nc,x.kmax+1){return}
  let(mut known,mut done,mut pcs)=(known,done,pcs.clone());
  let mut cons=false; // cons: the last entry gave an equation among colours that were already known
  if !propagate(ent,nv,nc,&mut known,&mut done,&mut cons,&mut pcs){return}
  x.stat[0]+=1;
  if !todo.is_empty()&&(cons||todo.len()<nv-1)&&realisable(ent,nv,nc,&Cfg{cap:20,md:3},&[],&mut [0;4]).is_empty(){return}
  if todo.is_empty(){x.stat[1]+=1;
    if realisable(ent,nv,nc,&Cfg{cap:20000,md:40},&[],&mut [0;4]).is_empty(){return}
    x.found.insert(canon(ent,nv,nc),nc);return}
  let(i,j)=todo[0];let top=nv+x.kmax;let cand:Vec<usize>=(0..j).chain(nv..nc).collect();
  let mut opts=vec![];
  for &a in &cand{for &b in &cand{if a<=b||!first{opts.push((a,b,nc))}}
    if nc<top{opts.push((a,nc,nc+1));if !first{opts.push((nc,a,nc+1))}}}
  if nc<top{opts.push((nc,nc,nc+1))}
  if nc+1<top{opts.push((nc,nc+1,nc+2))}
  for (a,b,n2) in opts{ent.push((i,j,a,b));grow(x,ent,nv,n2,&todo[1..],first&&a==b,known,done,&pcs);ent.pop();}}
// the new vector is longer than the old ones: it gets index nv, its S-colour gets number nv (new), and the other colours move up by one
fn extend(x:&mut Ex,ent:&[Ent],nv:usize,nc:usize,pcs:&[Simp]){
  let f=|c:usize|if c<nv{c}else{c+1};
  let mut e:Vec<Ent>=ent.iter().map(|&(i,j,a,b)|(i,j,f(a),f(b))).collect();
  let mut known=0u32;for c in 0..nc{known|=1<<f(c)}
  let q:Vec<Simp>=pcs.iter().map(|s|{let mut r:Simp=([[0;MC];MK],s.1);for t in 0..s.1{for c in 0..nc{r.0[t][f(c)]=s.0[t][c]}}r}).collect();
  let todo:Vec<(usize,usize)>=(0..nv).map(|i|(i,nv)).collect();
  let done=(1u32<<e.len())-1;
  grow(x,&mut e,nv+1,nc+1,&todo,true,known,done,&q)}
// pieces covering all realisations of a kept pattern (None: too many free parameters)
fn cover(ent:&[Ent],nv:usize,nc:usize,c:&Cfg)->Option<Vec<Simp>>{
  let ns=nullspace(ent,nc);if ns.len()>MK{return None}
  let mut s:Simp=([[0;MC];MK],ns.len());for t in 0..ns.len(){s.0[t]=ns[t]}
  let p=prob(nv,nc,ent);let mut a=vec![];clip(&p,s,&mut |x|{a.push(x);false});
  let mut out=vec![];for x in &a{let mut n=0;collect(&p,x,0,c,&mut n,&mut out)}Some(out)}

type Map=BTreeMap<Vec<Ent>,usize>;
// smallest equivalent pattern: replace p_i by -p_i for some i>0, renumber the colours that are no S-colours in order of appearance
fn canon(ent:&[Ent],nv:usize,nc:usize)->Vec<Ent>{
  let mut src=ent.to_vec();src.sort();let mut best:Option<Vec<Ent>>=None;
  for f in 0..1usize<<(nv-1){let f=f<<1;let mut name=[usize::MAX;MC];for i in 0..nv{name[i]=i}let mut nx=nv;
    let e:Vec<Ent>=src.iter().map(|&(i,j,a,b)|{let(a,b)=if (f>>i^f>>j)&1==1{(b,a)}else{(a,b)};
      for c in [a,b]{if name[c]==usize::MAX{name[c]=nx;nx+=1}}(i,j,name[a],name[b])}).collect();
    let _=nc;if best.as_ref().map_or(true,|z|e<*z){best=Some(e)}}
  best.unwrap()}
// all patterns on nv+1 vectors with at most nv+1+k colours whose restriction to the nv shortest vectors is in the list
fn stage(list:Map,nv:usize,k:usize,th:usize)->Map{
  let list:Vec<_>=list.into_iter().collect();let next=AtomicUsize::new(0);let acc=Mutex::new(([0u64;3],Map::new()));
  std::thread::scope(|s|{for _ in 0..th{s.spawn(||{loop{let n=next.fetch_add(1,Ordering::SeqCst);if n>=list.len(){break}
    let(e,nc)=&list[n];let mut f=Map::new();
    let c=if nullspace(e,*nc).len()>3{Cfg{cap:1000,md:10}}else{Cfg{cap:100,md:6}}; // any choice is allowed
    let pcs=cover(e,nv,*nc,&c).unwrap_or_else(||panic!("too many free parameters: {:?}",e));
    let mut x=Ex{kmax:k,found:&mut f,stat:[0;4]};extend(&mut x,e,nv,*nc,&pcs);
    let st=x.stat;let mut g=acc.lock().unwrap();g.0[0]+=pcs.len() as u64;g.0[1]+=st[0];g.0[2]+=st[1];g.1.extend(f);
    if n%5000==0{eprintln!("{} vectors: {}/{}",nv+1,n,list.len())}}});}});
  let(g,f)=acc.into_inner().unwrap();
  println!("{} vectors, at most {} colours: {} pieces, {} partial and {} complete patterns examined, {} kept",nv+1,nv+1+k,g[0],g[1],g[2],f.len());f}
fn main(){
  let a:Vec<String>=std::env::args().collect();
  let m:usize=a[1].parse().unwrap();let th:usize=a.get(2).map_or(1,|x|x.parse().unwrap());
  if a.get(4).map_or(false,|x|x=="all"){ALL.store(true,Ordering::Relaxed)}
  let k=m-1;                       // number of colours that are not S-colours
  let mut jobs:Vec<(Vec<Ent>,usize,u32)>=vec![];
  gen4(&mut G4{k,stop:3,f:&mut |e,nc,t|jobs.push((e.clone(),nc,t))},&mut vec![],4,0);
  let next=AtomicUsize::new(0);let acc=Mutex::new((Map::new(),[[0u64;4];12],0u64));
  std::thread::scope(|s|{for _ in 0..th{s.spawn(||{loop{let n=next.fetch_add(1,Ordering::SeqCst);if n>=jobs.len(){break}
    let(e,nc,t)=&jobs[n];let mut res=vec![];let mut st=[[0u64;4];12];let mut cnt=0;
    gen4(&mut G4{k,stop:6,f:&mut |e,nc,_|{cnt+=1;let mut w=[0;4];let l=res.len();
      for o in realisable(e,4,nc,&Cfg{cap:20000,md:40},&[2,4,5],&mut w){res.push((o,nc))}
      let d=nullspace(e,nc).len();w[0]=(res.len()-l) as u64;for i in 0..4{st[d][i]+=w[i]}}},&mut e.clone(),*nc,*t);
    let mut g=acc.lock().unwrap();for (o,nc) in res{g.0.insert(canon(&o,4,nc),nc);}for d in 0..12{for i in 0..4{g.1[d][i]+=st[d][i]}}g.2+=cnt;
    if n%50==0{eprintln!("4 vectors: job {}/{}",n,jobs.len())}}});}});
  let(mut cur,st,cnt)=acc.into_inner().unwrap();
  println!("4 vectors, at most {} colours: {} patterns; {} oriented patterns kept (up to equivalence)",4+k,cnt,cur.len());
  for d in 0..12{if st[d][1]>0{println!("  {} free parameters: {} patterns pass the linear step, {} oriented patterns, {} simplices tested, {} kept",d,st[d][1],st[d][2],st[d][3],st[d][0])}}
  let dump=|nv:usize,l:&Map|{if let Some(f)=a.get(3){let mut o=String::new();for (e,nc) in l{o+=&format!("{} {:?}\n",nc,e)}std::fs::write(format!("{}{}.txt",f,nv),o).unwrap()}};
  dump(4,&cur);
  for nv in 4..m{cur=stage(cur,nv,k,th);dump(nv+1,&cur)}
  for (e,nc) in &cur{println!("KEPT {} {:?}",nc,e)}
}
