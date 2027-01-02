"""Checked only after generating channel_crossing_trial.csv.
Separate retrospective audit plus next-block external comparator, not feedback.
"""
from pathlib import Path
import collections,csv,hashlib,sys
HERE=Path(__file__).resolve().parent
BASE=HERE.parent
sys.path.insert(0,str(BASE/'audit'))
from compare_current import model_screen,parse_model,neighbor_keys,MODELS,MODEL_FILES,MODEL_COUNTS
EXPECTED='4cb6638becf3c2691255bec8caed201c500d249c9fad56f362bfb5c08f218e5f'
assert hashlib.sha256((HERE/'channel_crossing_trial.csv').read_bytes()).hexdigest()==EXPECTED
def rd(p):
    with p.open(newline='') as f:return list(csv.DictReader(f))
def key(r):return int(r['Z']),int(r['A'])
rows=rd(HERE/'channel_crossing_trial.csv')
old=set(map(key,rd(BASE/'audit/reference2023.csv')))
current={key(r):r for r in rd(BASE/'audit/nubase2026_status_index.csv')}
prev=rd(BASE/'audit/current_priority.csv'); p=set(map(key,prev))
# RIPL inputs: original Git blob versions in M07-CURRENT.md.
# Save only the next-block addresses and their four needed neighbors.
needed=neighbor_keys(key(r) for r in rows if r['block']=='2')
subset=HERE/'next_block_model_mass_subset.csv'
if len(sys.argv)>2:
    raise SystemExit('usage: evaluate_channel_crossing_trial.py [RAW_RIPL_DIR]')
if len(sys.argv)==2:
    raw=Path(sys.argv[1])
    model_rows=[]
    for m,f,c in zip(MODELS,MODEL_FILES,MODEL_COUNTS):
        model_rows.extend(parse_model(raw/f,m,c,needed))
    if subset.exists():
        assert rd(subset)==[{k:str(v) for k,v in x.items()} for x in model_rows]
    else:
        with subset.open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=model_rows[0].keys(),lineterminator='\n');w.writeheader();w.writerows(model_rows)
model_rows=rd(subset)
masses={m:{key(x):int(x['mass_excess_keV']) for x in model_rows if x['model']==m} for m in MODELS}
assert sum(map(len,masses.values()))==len(model_rows)
def statuses(r):
    z,a=key(r)
    return {m:model_screen(masses[m],z,a)[0] for m in MODELS}
def positive(st):
    return sum(s=='positive_four' for s in st.values())>=2 and not any(s=='nonpositive' for s in st.values())
for g in ['isobar','isotone','isotope','exact_zero','isotope_pair_crosses_slot_wrap']:
    hist=[r for r in rows if r['block']=='0' and r[g]=='1']
    b1=[r for r in rows if r['block']=='1' and r[g]=='1']
    b2=[r for r in rows if r['block']=='2' and r[g]=='1']
    print(g,'hist',len(hist),sum(key(r) in old for r in hist),
          'b1',len(b1),sum(key(r) in p for r in b1),'b2',len(b2),sum(positive(statuses(r)) for r in b2))
print('Historical isotope pair slot phases')
for slot in range(4):
    hist=[r for r in rows if r['block']=='0' and r['isotope_pair_start_slot']==str(slot)]
    print(slot,len(hist),sum(key(r) in old for r in hist),sum(key(r) in current for r in hist))
result=[]
for r in rows:
    if r['block']=='2':
        st=statuses(r)
        result.append(dict(r,**st,NUBASE2026_present=int(key(r) in current),priority_screen=int(positive(st))))
print('Next block: confirmed comparison, not generator')
print('all',len(result),'priority_screen',sum(r['priority_screen'] for r in result),'NUBASE26_present',sum(r['NUBASE2026_present'] for r in result))
for r in result:
    if r['isobar']=='1' or r['priority_screen']:
        print(r['ID'],'R',r['R'],'isobar',r['isobar'],'isotope',r['isotope'],'isotone',r['isotone'],'phase',r['isotope_pair_start_slot'],'models',[r[m] for m in MODELS],'priority',r['priority_screen'])
with (HERE/'next_block_comparison.csv').open('w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=result[0].keys(),lineterminator='\n');w.writeheader();w.writerows(result)
