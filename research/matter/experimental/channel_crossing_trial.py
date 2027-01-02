"""Three native horizon crossings, plus a diagnostic of the 4-slot wrap.

The directions of a fixed-A, fixed-Z and fixed-N walk change R by 5,-2,3,
respectively. The two nearest states straddling zero (one if exact) are
selected in a direction iff |R| < the step size. No empirical input.
The optional phase wrap is a diagnostic, not a physical exclusion law.
"""
from pathlib import Path
import csv,sys,hashlib
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'core'))
from reduced_core import pell,construct_minimal,future_minimal,coordinates
p,q=pell(2);s=p+q
H=294;step=p*s
base=construct_minimal(H)
domain=base['consolidated']|future_minimal(H)
# One subsequent natural block, not yet in M07.
new=future_minimal(H+step)
domain|=new
def row(z,a):
    n=a-z;r,d=coordinates(z,n)
    iso_bar=abs(r)<s
    iso_z=abs(r)<q
    iso_n=abs(r)<p
    # R=+1 and R=-1 are the dual odd-Z isotope boundary.
    # Their compressed addresses share modulus 4, with a one-slot progression.
    phase=None
    if iso_z and r!=0:
        assert z%2==1 and abs(r)==1
        phase=(z//2)%4
        assert d%4==(phase+(r<0))%4
    return dict(ID=f'Z{z:03d}-A{a:03d}',Z=z,A=a,N=n,R=r,D=d,block=0 if a<=H else (1 if a<=H+step else 2),
                isobar=int(iso_bar),isotope=int(iso_z),isotone=int(iso_n),
                all_three=int(iso_bar and iso_z and iso_n),
                exact_zero=int(r==0),isotope_pair_start_slot="" if phase is None else phase,
                isotope_pair_crosses_slot_wrap=int(phase==3))
rows=[row(z,a) for z,a in sorted(domain,key=lambda t:(t[1],t[0]))]
for r in rows:
    assert r['isotope']==r['all_three']
    assert bool(r['isotope_pair_crosses_slot_wrap']) == (r['isotope']==1 and r['R']!=0 and r['Z']%8==7)
target=HERE/'channel_crossing_trial.csv'
with target.open('w',newline='') as f:
    wr=csv.DictWriter(f,fieldnames=rows[0].keys(),lineterminator='\n');wr.writeheader();wr.writerows(rows)
print('source_sha256',hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
print('output_sha256',hashlib.sha256(target.read_bytes()).hexdigest())
for b in range(3):
    g=[x for x in rows if x['block']==b]
    print('block',b,'addresses',len(g),*[f"{n}={sum(x[n] for x in g)}" for n in ('isobar','isotone','isotope','exact_zero','isotope_pair_crosses_slot_wrap')])
    if b: 
        print('isotope',[(x['Z'],x['A'],x['R'],x['isotope_pair_start_slot']) for x in g if x['isotope']])
        print('isotone',[(x['Z'],x['A'],x['R']) for x in g if x['isotone']])
