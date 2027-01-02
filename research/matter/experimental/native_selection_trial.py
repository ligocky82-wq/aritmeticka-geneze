"""Exploratory arithmetic-only selection, after M07.
Reads reduced_core.py only; no reference, observed nuclide or model tables.
Fixed rules: the existing two paths F,C, native birth, horizon bracket,
first arrival from each root, Pareto fronts (no weighted score), invariant
orbital continuation and exit. This is not a new generator.
"""
from pathlib import Path
import collections
import csv
import hashlib
import math
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'core'))
from reduced_core import construct_minimal, future_minimal, pell, coordinates, minimal_order

H=294  # already frozen in M07, not a new physical condition
p,q=pell(2)
s=p+q
da=p*s
dz=p*q
# The next layer is computed only to assess an exact arithmetic return.
result=construct_minimal(H+2*da)
past=construct_minimal(H)
domain=past['consolidated']|future_minimal(H)
F=result['F']; C=result['C']; B=result['intersection']
raw=next(iter(result['families'].values()))
raw_by_a=collections.defaultdict(list)
joint_by_a=collections.defaultdict(list)
for z,a in raw: raw_by_a[a].append(z)
for z,a in B: joint_by_a[a].append(z)

def R(z,a):return s*z-q*a
def dF(z,a):return min(abs(z-z0) for z0 in raw_by_a[a])
def dC(z,a):return abs(z-q*a//s)
def joint_first_horizon(z,a):
    return min(abs(R(x,a)) for x in joint_by_a[a])==abs(R(z,a))
def joint_signed_first(z,a):
    r=R(z,a)
    return ((r<=0 and r==max(R(x,a) for x in joint_by_a[a] if R(x,a)<=0))
         or (r>=0 and r==min(R(x,a) for x in joint_by_a[a] if R(x,a)>=0)))
def joint_first_factor(z,a):
    return dF(z,a)==min(dF(x,a) for x in joint_by_a[a])
def pareto(z,a):
    # Compare exact distance to R=0 and number of native unit steps to S.
    # No parameter decides how to trade those two distances.
    x,y=abs(R(z,a)),dF(z,a)
    return not any(abs(R(w,a))<=x and dF(w,a)<=y and
                   (abs(R(w,a))<x or dF(w,a)<y) for w in joint_by_a[a])
def orbit(z,a,t):return (z+t*dz,a+t*da)
def pred(z,a,k):return all(orbit(z,a,-i) in B for i in range(1,k+1))
def next_(z,a):return orbit(z,a,1) in B
def row(z,a):
    r,d=coordinates(z,a-z); assert r==R(z,a)
    joint=(z,a) in B
    return dict(ID=f'Z{z:03d}-A{a:03d}',Z=z,A=a,N=a-z,R=r,D=d,
                dF=dF(z,a),dC=dC(z,a),
                primitive=int(math.gcd(abs(r),abs(d))==1),
                horizon_exact=int(r==0),
                horizon_bracket=int(z in {q*a//s,(q*a+s-1)//s}),
                first_control=int((z,a) in C),
                both_paths=int(joint),
                joint_primitive=int(joint and math.gcd(abs(r),abs(d))==1),
                joint_first_horizon=int(joint and joint_first_horizon(z,a)),
                joint_signed_first=int(joint and joint_signed_first(z,a)),
                joint_first_factor=int(joint and joint_first_factor(z,a)),
                joint_pareto=int(joint and pareto(z,a)),
                joint_prev2=int(joint and pred(z,a,2)),
                joint_prev2_next=int(joint and pred(z,a,2) and next_(z,a)),
                joint_exit=int(joint and pred(z,a,2) and not next_(z,a)))

def main():
    rows=[row(z,a) for z,a in sorted(domain,key=lambda t:(t[1],t[0]))]
    assert len(rows)==5713
    target=Path(__file__).with_name('native_selection_trial.csv')
    with target.open('w',newline='') as f:
        wr=csv.DictWriter(f,fieldnames=rows[0].keys(),lineterminator='\n')
        wr.writeheader();wr.writerows(rows)
    print('native rows:',len(rows),'all via frozen arithmetic generator')
    print('source sha256',hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    print('result sha256',hashlib.sha256(target.read_bytes()).hexdigest())
    for name in list(rows[0])[9:]:
        print(name,sum(r[name] for r in rows),sum(r[name] for r in rows if r['A']>H))

if __name__=='__main__':main()
