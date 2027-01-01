"""Exact arithmetic checks of the signed address bridge; no empirical inputs."""
from math import gcd
from reduced_core import coordinates, inverse, pell

def encode(z,n):
    r,d=coordinates(z,n)
    m=4*abs(r)
    h,j=divmod(d,m) if m else (0,d)
    return r,j,h

def period(r):
    return 4*r//gcd(3,r)

p,q=pell(2)
assert (p,q)==(3,2)
assert (2*q*(p+q),2*p*(p+q))==(20,30)
counts={'negative_R':0,'zero_R':0,'positive_R':0}
for z in range(-150,151):
    for n in range(-150,151):
        a=z+n
        r,j,h=encode(z,n)
        m=4*abs(r)
        d=n-z
        assert d==j+m*h and inverse(r,d)==(z,n)
        assert a==2*r+5*d
        assert j%4==d%4
        assert gcd(z,n)==gcd(r,d)==gcd(r,j)
        if r:
            assert 0<=j<m
            t=period(abs(r))
            z1,n1=z+6*t,n+9*t
            assert encode(z1,n1)==(r,j,h+3//gcd(3,abs(r)))
            assert z1+n1-a==60*(abs(r)//gcd(3,abs(r)))
            assert all((z1+n1)%k==a%k for k in (20,30,60))
        else:
            assert encode(z+6,n+9)==(r,j+3,0)
        counts['negative_R' if r<0 else 'positive_R' if r>0 else 'zero_R']+=1
ret=0
for r in range(1,401):
    L=period(r)
    assert (L%6==0 and L%12==0)==(r%9==0)
    for t in range(2*L+1):
        assert (3*t)%(4*r)==0 if t%L==0 else (3*t)%(4*r)!=0
        ret+=1
s_count=0
for a in range(-200,201):
    for z in range(-100,101):
        assert (-3<=z-(2*a)//5<=3)==(-19<=5*z-2*a<=15)
        s_count+=1
print('Signed states:',sum(counts.values()),counts)
print('Return times:',ret,'for |R|=1..400')
print('Control-strip equivalence:',s_count)
print('PASS: M00 integer reconstruction, exact first return, lift growth, common divisor, scalar moduli; Python only')
