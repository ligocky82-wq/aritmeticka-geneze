"""Reproduce the existing diffraction identities, without catalogue data.

The FCC and diamond comparisons take their conventional bases as input.
They do not assign a physical crystal structure to a nuclear address.
"""
from itertools import product
from reduced_core import occupation, signature, read_four, compact_gram, construct_minimal

def dphase(v):
    a,b,c=v
    return (c-b,a-c,b-a)

def norm2(v):
    return sum(x*x for x in v)

def channels(z,a):
    rows=signature(z,a)
    clock=[rows[j%3][j%4] for j in range(12)]
    four=[read_four(r) for r in rows]
    u=tuple(p+n for p,n,_,_ in rows)
    v=tuple(p-n for p,n,_,_ in rows)
    assert len({(j%3,j%4) for j in range(12)}) == 12
    assert [r[0] for r in four] == [sum(clock[j] for j in range(12) if j%3==i) for i in range(3)] == [2*x for x in u]
    assert [r[1] for r in four] == [sum((-1)**j*clock[j] for j in range(12) if j%3==i) for i in range(3)] == [2*x for x in v]
    assert all(r[2:] == (0,0) for r in four)
    assert sum(u)==a and sum(v)==2*z-a
    return u,v

states=0
for a in range(1,295):
    for z in range(1,a+1):
        u,v=channels(z,a)
        du,dv=dphase(u),dphase(v)
        assert (norm2(du)==0)==(len(set(u))==1)==(a%3==0)
        assert (norm2(dv)==0)==(len(set(v))==1)
        assert 19528*a*a+19480*(a-2*z)**2+4096*(norm2(du)+norm2(dv))==compact_gram(z,a)
        states+=1
print("PASS: original F/readFour/Dphase, Gram split",states,"states")

cross=construct_minimal(294)["X"]
for z,a in cross:
    u0,v0=channels(z-6,a-15)
    u,v=channels(z,a)
    assert tuple(x-y for x,y in zip(u,u0))==(5,)*3
    assert tuple(x-y for x,y in zip(v,v0))==(-1,)*3
    assert dphase(u)==dphase(u0) and dphase(v)==dphase(v0)
print("PASS: inherited relative reads",len(cross),"crossings")

# Independent sign and quarter-phase table for the conventional bases.
powers=((1,0),(0,1),(-1,0),(0,-1))
for h,k,l in product(range(-8,9),repeat=3):
    slots=(1,(-1)**((h+k)%2),(-1)**((h+l)%2),(-1)**((k+l)%2))
    amp=read_four(slots)[0]
    assert amp==sum(slots)
    s=(h+k+l)%4
    diamond_slots=tuple(int(j==0)+int(j==s) for j in range(4))
    re,im=read_four(diamond_slots)[2:]
    assert (re,im)==(1+powers[s][0],powers[s][1])
    fcc=amp**2
    diamond=fcc*(re*re+im*im)
    uniform=(h%2==k%2==l%2)
    assert (fcc!=0)==uniform
    assert (diamond!=0)==(uniform and (h%2==1 or s==0))
    if uniform:
        assert (diamond==0)==(s==2)
print("PASS: known FCC/diamond given-basis rules",17**3,"signed Miller index triples")
