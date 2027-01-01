"""Empirical comparison, independent of generator input.
Native output saved before opening catalogue and external-status tables.
"""
from pathlib import Path
import sys,csv,math
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base/'core'))
from reduced_core import construct,future,construct_minimal,future_minimal,coordinates
A=294
minimal="--minimal" in sys.argv
c=construct_minimal(A) if minimal else construct(A)
f=future_minimal(A) if minimal else future(A)
all_addresses=c['consolidated']|f
def descriptor(z,a):
    r,d=coordinates(z,a-z); j=d%(4*r) if r>0 else ''
    return (f'Z{z:03d}-A{a:03d}',z,a,a-z,r,d,j,int(math.gcd(z,a-z)==1))
def rows():
    for z,a in sorted(all_addresses,key=lambda t:(t[1],t[0])):
        t=(z,a)
        origin='future_intersection' if t in f else '+'.join(k for k in ('F','C','X') if t in c[k])
        yield (*descriptor(z,a),origin)
head=['ID','Z','A','N','R','D','j_for_R_positive','primitive','source']
native_rows=list(rows())
with open(base/'core/native_addresses.csv','w',newline='') as f0:
    w=csv.writer(f0);w.writerow(head);w.writerows(native_rows)
# Freeze arithmetic before checking reference.
import hashlib
print('native sha256',hashlib.sha256((base/'core/native_addresses.csv').read_bytes()).hexdigest())
def read(path):
    with open(path,newline='') as f:return list(csv.DictReader(f))
ref={(int(t['Z']),int(t['A'])):t['label'] for t in read(base/'audit/reference2023.csv')}
ext={(int(t['Z']),int(t['A'])):t for t in read(base/'audit/externally_reviewed.csv')}
proj={(r,d%(4*r)) for z,a in ref for r,d in [coordinates(z,a-z)] if r>0}
first_gap=lambda r,j: r in (13,14,15) and j!='' and (r,j) not in proj
candidate=[]
for row in native_rows:
    _,z,a,n,r,d,j,prim,source=row;t=(z,a)
    if t in ref and t not in f:continue
    status=ext.get(t,{}).get('status','not_reviewed_against_current_evidence')
    status_source=ext.get(t,{}).get('source','')
    # Reference-anchored priority is explicitly empirical, not a pure prediction.
    anchor1=(z-12,a-30);anchor2=(z-6,a-15)
    anchored=t in f and all(x in ref and x in c['intersection'] for x in (anchor1,anchor2))
    tags=[]
    if first_gap(r,j):tags.append('first_projected_gap_R13_R15')
    if t in c['intersection']:tags.append('two_arithmetic_paths')
    if t in f:tags.append('extrapolation_A295_A309')
    if anchored:tags.append('two_empirical_anchors')
    if z>118:tags.append('beyond_Z118')
    if z>n:tags.append('Z_greater_N')
    candidate.append((*row,'snapshot_2023_absent' if t not in ref else 'snapshot_2023_present',status,';'.join(tags),ref.get(anchor1,'') if anchored else '',ref.get(anchor2,'') if anchored else '',status_source))
with open(base/'audit/candidates.csv','w',newline='') as f0:
    w=csv.writer(f0);w.writerow(head+['snapshot_status','external_status','tags','anchor1','anchor2','external_source']);w.writerows(candidate)
assert len(c['consolidated'])==5660 and len(c['consolidated']&set(ref))==2635
assert len(f)==53 and len(candidate)==3078
assert sum('two_empirical_anchors' in x[-4] for x in candidate)==6
print('reference address overlap',len(c['consolidated']&set(ref)))
print('candidate register',len(candidate),'historical gaps 3025; future 53')
print('externally reviewed',len(ext))
for x in candidate:
    if 'first_projected_gap_R13_R15' in x[-4] and x[4] in (13,14):
        print(x[0],x[4],x[6],x[-5],x[-4])
