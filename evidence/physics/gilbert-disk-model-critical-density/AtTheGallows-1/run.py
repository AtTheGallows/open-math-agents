"""Exact upper certificate for unit-distance planar Gilbert percolation."""
from fractions import Fraction as F
import json

# Coordinates (x,z) mean the Euclidean point (x,sqrt(3)*z).
def add(p,q): return (p[0]+q[0],p[1]+q[1])
def sub(p,q): return (p[0]-q[0],p[1]-q[1])
def scale(s,p): return (s*p[0],s*p[1])
def det(p,q): return p[0]*q[1]-p[1]*q[0]
def rot(p): return ((p[0]-3*p[1])/2,(p[0]+p[1])/2)
def turns(p):
    for _ in range(6):
        yield p
        p=rot(p)
def adjacent(polygon): return zip(polygon,polygon[1:]+polygon[:1])
def area(polygon): return sum((det(p,q) for p,q in adjacent(polygon)),F(0))/2
def side(p,q,x): return det(sub(q,p),sub(x,p))
def norm2(p): return p[0]**2+3*p[1]**2
def clipped(polygon,p,q):
    if not polygon:return []
    vals=[side(p,q,v) for v in polygon]
    if min(vals)>=0:return polygon
    out=[]
    for i,(v,c) in enumerate(zip(polygon,vals)):
        u,b=polygon[i-1],vals[i-1]
        if b*c<0:out.append(add(u,scale(b/(b-c),sub(v,u))))
        if c>=0:out.append(v)
    return out
root_lower=F(1732050807568877,10**15)
assert 0<root_lower and root_lower**2<3
def down(x):
    return F((x.numerator*10**12)//x.denominator,10**12)
def physical_area(poly):return down(root_lower*area(poly))
d=F(536325,10**6)
e=F(197005,10**6)
c=F(969588,10**6)
t=F(502797,10**6)
f=F(54699,10**6)
origin=(F(0),F(0))
H=list(turns((F(0),d/3)))
v=H[0]; m=scale(c,v)
u=add(v,scale(e,sub(H[-1],v)))
w=add(v,scale(e,sub(H[1],v)))
corners=[u,add(add(m,scale(t,sub(u,m))),scale(f,sub(v,m))),m,
         add(add(m,scale(t,sub(w,m))),scale(f,sub(v,m))),w]
K=[p for group in zip(*(turns(p) for p in corners)) for p in group]
for A in (H,K):
    assert len(set(A))==len(A) and set(map(rot,A))==set(A)
    assert all(side(p,q,x)>=0 for p,q in adjacent(A) for x in A)
    assert all(side(p,q,origin)>0 for p,q in adjacent(A))
assert all(side(p,q,x)>=0 for p,q in adjacent(H) for x in K)
assert all(norm2(sub(x,y))<=1 for x in K for y in H)
# Inscribed regular-sector rational polygon, with no rounded coordinates.
n=224
sector=[]
for j in range(n):
    a=F(j,3*n)
    sector.append(((1-3*a*a)/(1+3*a*a),2*a/(1+3*a*a)))
D=[p for group in zip(*(turns(p) for p in sector)) for p in group]
assert all(norm2(p)==1 for p in D)
assert all(det(p,q)>0 for p,q in adjacent(D))
def visible(poly,x):
    # Clip the translated unit disk polygon against a handful of fixed edges.
    offset=sub(x,(d,F(0)))
    V=[add(p,offset) for p in D]
    for p,q in adjacent(poly):V=clipped(V,p,q)
    return physical_area(V)
vertices=[origin]+K
core=[visible(K,x) for x in vertices]
full=[visible(H,x) for x in vertices]
k=physical_area(K)
def exp_bounds(x):
    assert 0<=x<=2
    y=F(1); s=y
    for i in range(1,25):
        y=-x*y/i; s+=y
    return s-x*y/25,s
lam=F(31963,10000)
failure=F(0)
for j in range(len(K)):
    ix=(0,j+1,(j+1)%len(K)+1)
    a=min(core[i] for i in ix)
    h=min(full[i] for i in ix)
    assert 0<=a<=k and a<=h
    # F(a,h,k)=exp(-lambda h)+exp(-lambda k)(1-exp(-lambda(h-a))).
    bound=exp_bounds(lam*h)[1]+exp_bounds(lam*k)[1]*(1-exp_bounds(lam*(h-a))[0])
    failure=max(failure,bound)
assert failure <= F(499997990603,10**12) < F(1,2)
print(json.dumps({"interval":["0.7698","3.1963"]}))
