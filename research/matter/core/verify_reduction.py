"""Independent finite equivalence checks against the archived original code."""
import sys
from pathlib import Path
from fractions import Fraction as Q
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'history'))
import native_core_original as old
import reduced_core as new
from math import gcd

for h in (294,309):
    o,_,_=old.construct(h);n=new.construct(h)
    assert n['F']==o['factor_isobar'] and n['C']==o['control_isobar']
    assert n['X']==o['crossing'] and n['consolidated']==o['consolidated']
    assert n['intersection']==o['intersection']
    assert all(f<=o['S_factors'] for f in n['families'].values())
    assert set.union(*n['families'].values())==o['S_factors']
    assert o['prefix']<=o['S_factors'] and o['control_70div169_isobar']<=o['union']
    print('H',h,'permutation families',[(k,len(v)) for k,v in n['families'].items()])
    print('F,C,X,intersection,consolidated',*(len(n[k]) for k in ('F','C','X','intersection','consolidated')))
assert new.future(294)==old.future_addresses(294)
print('Future equals original:',len(new.future(294)))
H=old.derive_gram();states=0
for a in range(1,295):
    for z in range(1,a+1):
        assert old.signature(z,a)==new.signature(z,a)
        assert old.gram(z,a,H)==new.compact_gram(z,a)
        n=a-z;r,d=new.coordinates(z,n)
        assert new.inverse(r,d)==(z,n) and gcd(r,d)==gcd(z,n)
        for p,n0,e,n1 in new.signature(z,a):
            assert new.read_four((p,n0,e,n1))==(2*(p+n0),2*(p-n0),0,0)
        states+=1
print('State, projection and Gram equivalence:',states)
d,k=new.pell(2);xp,gp=new.pell(7);x,g=new.pell(8)
oldH=Q(d**3)+Q(g,x)+Q(gp,2*k*x)+Q(xp*g-x*gp,x)+Q(xp*xp-2*gp*gp-x*x+2*g*g,d**3*g)
H,al,mu,scale=new.constant_model()
assert H==oldH==Q(22070756,794529)
assert al==Q(3024488101,22070756) and mu==Q(66135755417,36018648)
assert (al-137)*(mu-1836)==scale==Q(3,544)
print('Five-term reduction preserves model:',H,al,mu,'residual product',scale)
print('PASS; Python only. No empirical inputs.')
