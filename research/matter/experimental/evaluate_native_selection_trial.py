"""External evaluation only; consumes frozen native trial and frozen M07 labels."""
from pathlib import Path
import csv,hashlib,collections
HERE=Path(__file__).resolve().parent
BASE=HERE.parent
EXPECTED='6c12dbaa6cb88c0b6b2a14b747fe8a35197814e0b0312a0fd7d5f026ea8a95ab'
assert hashlib.sha256((HERE/'native_selection_trial.csv').read_bytes()).hexdigest()==EXPECTED
def read(p):
    with p.open(newline='') as f:return list(csv.DictReader(f))
rows=read(HERE/'native_selection_trial.csv')
label=read(BASE/'audit/current_comparison.csv')
priority=read(BASE/'audit/current_priority.csv')
ref=read(BASE/'audit/reference2023.csv')
n26=read(BASE/'audit/nubase2026_status_index.csv')
def key(r):return int(r['Z']),int(r['A'])
all_states=set(map(key,rows))
assert all_states==set(map(key,read(BASE/'core/native_addresses.csv')))
known=set(map(key,ref))
nonhash={key(r) for r in n26 if 'evaluated' in (r['mass_status'],r['half_life_status'])}
absent={key(r) for r in label if r['NUBASE2026']=='absent'}
p=set(map(key,priority))
prior_new={x for x in p if x[0]>118}
future={x for x in all_states if x[1]>294}
rules=['all']+list(rows[0])[8:]
out=[]
for method in rules:
    selected={key(r) for r in rows if method=='all' or int(r[method])}
    a=selected&absent
    n=selected&prior_new
    fut=selected&future
    p_hit=a&p
    out.append(dict(rule=method,all_addresses=len(selected),ref2023_hits=len(selected&known),
                    nubase26_nonhash_hits=len(selected&nonhash),absent_candidates=len(a),
                    priority_hits=len(p_hit),priority_hist_hits=len(p_hit-future),
                    priority_future_hits=len(p_hit&future),new_element_priority_hits=len(n),
                    selected_extrapolations=len(fut),
                    selected_extrapolations_absent=len(fut&absent),
                    selected_new_Z=len({z for z,a in fut if z>118}),
                    new_Z_priority_hits=len({z for z,a in n})))
with (HERE/'native_selection_evaluation.csv').open('w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=out[0].keys(),lineterminator='\n');w.writeheader();w.writerows(out)
for x in out:
    print(x['rule'],x['all_addresses'],x['ref2023_hits'],x['absent_candidates'],x['priority_hits'],x['priority_hist_hits'],x['priority_future_hits'],x['selected_extrapolations'],x['new_Z_priority_hits'])
print('future priority per rule')
for method in rules:
    print(method,[(int(r['Z']),int(r['A'])) for r in rows if int(r['A'])>294 and key(r) in p and (method=='all' or int(r[method]))])
print('all priority R, D, birth, sources')
print(collections.Counter(int(r['R']) for r in rows if key(r) in p))
print(collections.Counter((r['primitive'],r['both_paths'],r['first_control']) for r in rows if key(r) in p))
