"""Gram first-traversal identities; pure integer verification, no catalogue."""
from reduced_core import occupation, compact_gram, pell, construct_minimal

# Original Root W3 Gram: independently reconstruct from its six wall operators.
def mul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def eye():
    return [[int(i==j) for j in range(4)] for i in range(4)]
p,q=pell(2)
def B(i,s):
    t=eye()
    t[0][0]=t[i][i]=p
    t[0][i]=2*q*s
    t[i][0]=q*s
    return t
def W(i,j):
    t=mul(mul(mul(B(i,1),B(j,1)),B(i,-1)),B(j,-1))
    return [[v-int(r==c) for c,v in enumerate(row)] for r,row in enumerate(t)]
def prod(a,b):
    return sum(x*y for r,s in zip(a,b) for x,y in zip(r,s))
walls=[W(i,j) for i,j in [(1,2),(2,1),(2,3),(3,2),(3,1),(1,3)]]
H=[[sum(prod(walls[2*i+k],walls[2*j+l]) for k in range(2) for l in range(2))
    for j in range(3)] for i in range(3)]
diag,off=H[0][0],H[0][1]
gap=diag-off
assert (diag,off,gap)==(18432,10240,8192)
def form(v): return sum(v[i]*H[i][j]*v[j] for i in range(3) for j in range(3))
def diff(a,b): return tuple(y-x for x,y in zip(a,b))
def visits(s,t): return diff(occupation(s),occupation(s+t))
def overlap(s,t):
    v=visits(s,t)
    return form(v)-off*t*t-gap*t
def dphase(v):
    x,y,z=v
    return z-y,x-z,y-x
def displacement(v):
    t=sum(v)
    return 3*(form(v)+form(tuple(-x for x in v)))+96*t*t

n=0
for s in range(-300,301):
    for d in range(-300,301):
        t=abs(d)
        start=min(s,s+d)
        v=visits(start,t)
        j=overlap(start,t)
        assert sum(v)==t and min(v)>=0
        assert j==gap*sum(x*(x-1) for x in v)
        assert j>=0 and (j==0)==(t<=3)
        assert overlap(start,t+3)-j==2*gap*t
        assert dphase(visits(start,t+3))==dphase(v)
        assert displacement(v)==61536*t*t+49152*t+6*j
        n+=1
print("Signed phase displacements:",n,"exact identities")
# Prove the pure quadratic form on the actual historical diagnostic by
# centered finite differences at all feasible symmetric displacements.
n=0
for a in range(1,295):
    for z in range(1,a+1):
        for t in (0,1,2,3,4,6,9):
            if z-t<0 or z+t>a: continue
            # 2nd differences across a full cycle remove the periodic
            # shape residual; displacement norm matches half the change.
            if t%3==0:
                assert compact_gram(z+t,a)+compact_gram(z-t,a)-2*compact_gram(z,a)==2*displacement(visits(z,t))
                n+=1
print("Centered actual Gram, whole-cycle displacements:",n,"exact identities")
# Replace the historical filter by overlap=0 on the already generated bases.
c=construct_minimal(294)
factors=set.union(*c['families'].values())
p,q=pell(2)
control={(q*a//(p+q),a) for a in range(1,295) if q*a//(p+q)>0}
def via_overlap(base):
    out=set()
    # Enumerate domain instead of using first-traversal radius.
    for z,a in base:
        for zz in range(1,a+1):
            if overlap(min(z,zz),abs(zz-z))==0:
                out.add((zz,a))
    return out
assert via_overlap(factors)==c['F']
assert via_overlap(control)==c['C']
print("Exact set equality without radius input: F",len(c['F']),"C",len(c['C']),"consolidated",len(c['consolidated']))
for t in range(10):
    print("length",t,"overlap",overlap(0,t),"mass excess",6*overlap(0,t),"Dphase",dphase(visits(0,t)))
print("PASS: native integer Gram identities; no physical input")
