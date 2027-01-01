"""Audit only: compare the existing registry with higher phase-overlap layers.
No change to the generator, its candidate labels, or its selection threshold.
"""
from pathlib import Path
import sys,csv
from collections import Counter,defaultdict
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base/'core'))
from reduced_core import construct_minimal,pell,occupation
c=construct_minimal(294)
p,q=pell(2)
seeds=set.union(*c['families'].values())|{(q*a//(p+q),a) for a in range(1,295) if q*a//(p+q)>0}
by_a=defaultdict(list)
for z,a in seeds: by_a[a].append(z)
def score(z,a):
    distance=min(abs(z-s) for s in by_a[a])
    s=min(s for s in by_a[a] if abs(z-s)==distance)
    v=tuple(y-x for x,y in zip(occupation(min(z,s)),occupation(max(z,s))))
    j=8192*sum(x*(x-1) for x in v)
    return distance,j,s
# Freeze layer assignments before opening the historical reference.
layers={(z,a):score(z,a) for a in range(1,295) for z in range(1,a+1)}
with open(base/'audit/reference2023.csv',newline='') as f:
    ref={(int(t['Z']),int(t['A'])):t['label'] for t in csv.DictReader(f)}
ref={k:v for k,v in ref.items() if k in layers}
miss=set(ref)-c['consolidated']
print('Reference within arithmetic horizon:',len(ref))
print('Registry overlap:',len(set(ref)&c['consolidated']))
print('Reference rows outside current registry:',len(miss))
print('Outside current registry by nearest displacement:',sorted(Counter(layers[k][0] for k in miss).items()))
print('Layer distance | outside registry total | reference rows | not in snapshot')
for t in range(4,11):
    layer={k for k,v in layers.items() if v[0]==t}-c['consolidated']
    n=len(layer&set(ref))
    print(t,len(layer),n,len(layer)-n)
for key in [(50,100),(92,240)]:
    if key in miss:
        print('historical reference example',ref[key], 'Z,A',key,'distance,J,seed',layers[key])
assert len(ref)==3383 and len(miss)==748
assert all(layers[k][0]>3 for k in miss)
print('No acceptance rule changed; all previously frozen candidates unchanged.')
