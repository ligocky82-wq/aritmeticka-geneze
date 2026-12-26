from pathlib import Path
import re,csv,collections
d=Path(__file__).parent
files=[d/'AritmetickaGeneze'/(n+'.lean') for n in 'Root History Words Filters GenesisII Book'.split()]+[d/'AritmetickaGeneze.lean']
text='\n'.join(f.read_text() for f in files)
mapping=[(f.relative_to(d),i+1) for f in files for i,l in enumerate((f.read_text()+'\n').splitlines())]
code=re.sub(r'/-.*?-/|--[^\n]*',lambda m:'\n'*m[0].count('\n'),text,flags=re.S)
src=text.splitlines()
counts=collections.Counter()
with (d/'Declarations.tsv').open('w') as f:
 out=csv.writer(f,delimiter='\t')
 out.writerow(['source','module','line','kind','local_name'])
 origin='entry'
 for i,l in enumerate(code.splitlines(),1):
  if src[i-1].startswith('-- SOURCE '):origin=src[i-1][10:]
  if l.startswith('namespace UDG.GeometricClosure'):origin='GeometricClosure'
  if l.startswith('namespace UDG.MassRatio'):origin='MassRatio'
  m=re.match(r'^(?:@\[[^]]*\] |private |protected |noncomputable )*(theorem|lemma|def|abbrev|structure|inductive|class)\s+([\w.\x27]+)',l)
  if m:
   out.writerow([origin,*mapping[i-1],*m.groups()])
   counts[m[1]]+=1
print(counts)
