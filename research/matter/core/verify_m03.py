"""Exact M03 checks: word conjugacy, mechanical counts, and single-family output.
The theorem for every finite horizon is proved combinatorially in docs/matter/M03.md;
these finite tests are independent of any nuclide catalogue.
"""
from itertools import product
from reduced_core import rules, word_update, substitute, legal_pairs, construct, construct_minimal

all_rules=rules()
u,v=word_update('a','b')
g=all_rules[u+'/'+v]
s=all_rules[u+'/'+v[::-1]]
assert all('bb' in legal_pairs(rule) for rule in all_rules.values())

# The four-rule common-leading-letter chain.
chain=['bab/ba','abb/ab','bba/ba','bab/ab']
# Orient the edges by the actual common-leading-letter move.
edges=[]
for a,b in zip(chain,chain[1:]):
    for f,h in ((a,b),(b,a)):
        fr=all_rules[f]; to=all_rules[h]
        c=fr['a'][0]
        if fr['b'][0]==c and all(fr[x][1:]+c==to[x] for x in 'ab'):
            edges.append((fr,to,c))
            break
    else:
        raise AssertionError((a,b))

conj_count=0
for fr,to,c in edges:
    for size in range(9):
        for letters in product('ab',repeat=size):
            w=''.join(letters)
            assert substitute(w,fr)+c==c+substitute(w,to)
            conj_count+=1

# Prefix count of G^n(a) or G^n(b) is exactly floor((k*m+s)/l).
prefix_count=0
cyclic_count=0
for seed in 'ab':
    w=seed
    sw=seed
    l,m,s0=1,int(seed=='a'),0
    for level in range(10):
        assert len(w)==len(sw)==l and w.count('a')==sw.count('a')==m
        c=0
        for k in range(l+1):
            assert c==(k*m+s0)//l
            prefix_count+=1
            if k<l:c+=w[k]=='a'
        # All circular windows of S contain the floor/ceil count of G.
        # Count each window by one prefix-difference pass over two copies.
        if level<=8:
            wg=w+w; ws=sw+sw
            pg=[0];ps=[0]
            for a,b in zip(wg,ws):
                pg.append(pg[-1]+(a=='a'));ps.append(ps[-1]+(b=='a'))
            for A in range(1,min(l,309)+1):
                gc={pg[i+A]-pg[i] for i in range(l)}
                sc={ps[i+A]-ps[i] for i in range(l)}
                q,r=divmod(A*m,l)
                assert gc==({q,q+1} if r else {q})
                assert gc<=sc
                assert len(sc)==max(sc)-min(sc)+1
                assert sum(ps[i+A]-ps[i] for i in range(l))==A*m
                cyclic_count+=l
        w=substitute(w,g); sw=substitute(sw,s)
        l,m,s0=2*l+m,l,l-s0-1

print('Conjugacy word checks:',conj_count)
print('Exact G prefix checks:',prefix_count)
print('Cyclic window comparisons:',cyclic_count)

# Exact sets, including all downstream selections.
for H in (294,309,600):
    old=construct(H)
    new=construct_minimal(H)
    assert set.union(*old['families'].values())==set.union(*new['families'].values())
    for k in ('F','C','X','intersection','consolidated'):
        assert old[k]==new[k],(H,k)
    print('H',H,'factor counts',len(set.union(*new['families'].values())),
          'F,C,X,intersection,total',*(len(new[k]) for k in ('F','C','X','intersection','consolidated')))

# The first traversal is the maximal nonrepeating run: three moves in either direction.
assert all(len({(z+sgn*i)%3 for i in range(n)})==n if n<=3
           else len({(z+sgn*i)%3 for i in range(n)})<n
           for z in range(-20,21) for sgn in (-1,1) for n in range(10))
pairs={(d,e):5*d-e for d in range(-3,4) for e in range(5)}
assert set(pairs.values())==set(range(-19,16)) and len(set(pairs.values()))==len(pairs)==35
for r in range(-19,16):
    d=(r+4)//5;e=5*d-r
    assert pairs[d,e]==r
print('Three-plane first traversal and 35 unique displacement/remainder pairs: PASS')
print('PASS: M03; exact arithmetic only')
