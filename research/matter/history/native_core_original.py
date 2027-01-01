"""Native integer core. No IO, catalogue, experimental values or external packages.

The two letter rules are enumerated from the original update (U,V)->(VVU,VU).
The alternate rule is obtained by reversing the two-letter image of b.
"""
def tick(p,q): return p+2*q,p+q
def pell(n):
    p,q=1,0
    for _ in range(n): p,q=tick(p,q)
    return p,q

def update(u,v): return v+v+u,v+u
g_a,g_b=update("a","b")
RULES={"G":{"a":g_a,"b":g_b},"S":{"a":g_a,"b":g_b[::-1]}}
PLANES=("xy","yz","zx")
PLANE_ORDER=(0,2,1) # established Kniha II ordering

def substitute(word, rule):
    return "".join(rule[c] for c in word)

def iterate(word, rule, n):
    for _ in range(n):
        word = substitute(word, rule)
    return word

def prefix_a(word):
    counts = [0]
    for c in word:
        counts.append(counts[-1] + (c == "a"))
    return counts

def original_prefixes(max_a, n):
    result = set()
    for r in RULES.values():
        for seed in "ab":
            w = iterate(seed, r, n)
            assert len(w) >= max_a, "Increase --prefix-iteration for this horizon"
            pp = prefix_a(w[:max_a])
            result.update((z,a) for a in range(1,max_a+1)
                          for z in (pp[a], a-pp[a]) if z>0)
    return result

def legal_pairs(rule):
    """Least fixed point: internal pairs plus pairs across legal boundaries."""
    pairs = set()
    while True:
        new = {v[i:i+2] for y in {"a","b"} | pairs
               for v in [substitute(y,rule)] for i in range(len(v)-1)}
        assert pairs <= new
        if new == pairs:
            return tuple(sorted(new))
        pairs = new

def factors(max_a):
    """All factors at this horizon, not a sample of offsets.

    Choose m so both m-th supertiles have length >= max_a. Any window
    crosses at most two such supertiles. Every legal pair occurs in some
    iterate; both letters occur in both images, so earlier factors are
    included as well. A sliding count changes only by -1, 0, or +1,
    hence each finite witness word realizes every count between its extrema.
    """
    sets, witnesses, metadata = {}, {}, {}
    for name, rule in RULES.items():
        w={"a":"a","b":"b"}
        m=0
        while min(map(len,w.values())) < max_a:
            w={x:substitute(y,rule) for x,y in w.items()}
            m+=1
        pairs=legal_pairs(rule)
        metadata[name]=(m,pairs,tuple(len(w[x]) for x in "ab"))
        found=set()
        for parent in pairs:
            text="".join(w[x] for x in parent)
            pp=prefix_a(text)
            for A in range(1,max_a+1):
                # First witness for every count, calculated without a catalogue.
                positions={}
                for j in range(len(text)-A+1):
                    positions.setdefault(pp[j+A]-pp[j],j)
                assert len(positions)==max(positions)-min(positions)+1
                for a_count,offset in sorted(positions.items()):
                    for PE,Z in (("a",a_count),("b",A-a_count)):
                        if Z>0:
                            key=(Z,A)
                            found.add(key)
                            witnesses.setdefault(key,(name,parent,m,offset,PE))
        sets[name]=found
    return sets,witnesses,metadata

def occupancy(k):
    q,r=divmod(k,3)
    return (q+(r>=1),q,q+(r==2))

def signature(Z,A):
    p=occupancy(Z)
    n=tuple(a-b for a,b in zip(occupancy(A),p))
    assert min(n)>=0
    return tuple((x,y,x,y) for x,y in zip(p,n))

def gram(Z,A,H):
    """Two inverse shifts and same-plane pairs, as in beta-III.
    A diagnostic, not a mass or energy law."""
    p=occupancy(Z)
    n=tuple(a-b for a,b in zip(occupancy(A),p))
    def form(v):
        return sum(v[i]*H[i][j]*v[j] for i in range(3) for j in range(3))
    return 3*(form(p)+form(n))+96*(Z*Z+sum(n)**2+Z*sum(n))

def matmul(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in zip(*b)) for r in a)
def eye(n):
    return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
def matrix_sub(a,b):
    return tuple(tuple(x-y for x,y in zip(r,s)) for r,s in zip(a,b))
def matrix_add(a,b):
    return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(a,b))
def inner(a,b):
    return sum(x*y for r,s in zip(a,b) for x,y in zip(r,s))

def derive_gram():
    # The first nontrivial double tick from exactly (1,0).
    p,q=1,0
    for _ in range(2):
        p,q=p+2*q,p+q
    assert (p,q)==(3,2)
    def B(i,s):
        rows=[list(r) for r in eye(4)]
        rows[0][0]=rows[i][i]=p
        rows[0][i]=2*q*s;rows[i][0]=q*s
        return tuple(tuple(r) for r in rows)
    def W(i,j):
        return matrix_sub(matmul(matmul(B(i,1),B(j,1)),matmul(B(i,-1),B(j,-1))),eye(4))
    P=[]
    for i,j in ((1,2),(2,3),(3,1)):
        a,b=W(i,j),W(j,i)
        assert inner(a,a)==inner(b,b)==4896
        P.append(matrix_add(a,b))
    H=tuple(tuple(inner(a,b) for b in P) for a in P)
    assert H==((18432,10240,10240),(10240,18432,10240),(10240,10240,18432))
    return H

def extend(source, radius):
    return {(Z+d,A) for Z,A in source for d in range(-radius,radius+1)
            if 1<=Z+d<=A}

def verify_walk(Z0,Z,A):
    """Each step changes a single plane in four slots. Every three
    consecutive unit steps of the same sign visit all three planes."""
    if Z0==Z: return ()
    s=1 if Z>Z0 else -1
    used=[]
    for z in range(Z0,Z,s):
        h0,h1=signature(z,A),signature(z+s,A)
        d=tuple(tuple(b-a for a,b in zip(r,t)) for r,t in zip(h0,h1))
        active=[i for i,row in enumerate(d) if any(row)]
        assert len(active)==1 and d[active[0]]==(s,-s,s,-s)
        assert sum(x*x for r in d for x in r)==4
        assert all(r[0]-r[2]==r[1]-r[3]==0 for r in d)
        used.append(active[0])
    if len(used)==3: assert len(set(used))==3
    return tuple(PLANES[i] for i in used)


def pell_projection(horizon,ticks):
    p,q=pell(ticks)
    return {(a*q//(p+q),a) for a in range(1,horizon+1) if a*q//(p+q)>0}

def phase_vector():
    p,q=pell(2)
    k=len(PLANES)
    return k*q,k*p

def construct(horizon=294,prefix_iterations=12):
    """Finite audit horizon is a parameter. Returns address sets, not existence."""
    prefix=original_prefixes(horizon,prefix_iterations)
    assert prefix==original_prefixes(horizon,prefix_iterations+2)
    fam,witness,meta=factors(horizon)
    window=set.union(*fam.values())
    assert prefix<=window
    # Historical projections from the first and third double-ticks.
    control=pell_projection(horizon,2); control3=pell_projection(horizon,6)
    r=len(PLANES)
    izobar=extend(window,r); slope_izobar=extend(control,r)
    slope3_izobar=extend(control3,r)
    union=izobar|slope_izobar
    dz,dn=phase_vector(); da=dz+dn
    crossing={(z+dz,a+da):(z,a) for z,a in union
              if 2*z>a and 2*(z+dz)<=a+da<=horizon}
    for (z,a),(z0,a0) in crossing.items():
        h0,h1=signature(z0,a0),signature(z,a)
        p,q=pell(2)
        assert all(tuple(y-x for x,y in zip(u,v))==(q,p,q,p) for u,v in zip(h0,h1))
    # Check every factor-isobar address against its explicit source.
    from collections import defaultdict
    by_a=defaultdict(set)
    for z,a in window: by_a[a].add(z)
    paths={}
    H=derive_gram()
    for z,a in izobar:
        z0=min((s for s in by_a[a] if abs(s-z)<=r),key=lambda s:(abs(s-z),s))
        rule,parent,n,pos,pe=witness[z0,a]
        word=iterate(parent,RULES[rule],n)[pos:pos+a]
        assert len(word)==a and word.count(pe)==z0
        planes=verify_walk(z0,z,a)
        paths[z,a]=(z0,rule,parent,n,pos,pe,z-z0,planes,gram(z,a,H))
    return {"prefix":prefix,"control_2div5":control,"control_70div169":control3,
            "G_factors":fam["G"],"S_factors":fam["S"],"factors":window,
            "factor_isobar":izobar,"control_isobar":slope_izobar,"control_70div169_isobar":slope3_izobar,
            "intersection":izobar&slope_izobar,"union":union,"crossing":set(crossing),
            "crossing_new":set(crossing)-union,"consolidated":union|set(crossing)},paths,crossing

def future_addresses(horizon=294):
    p,q=pell(2); da=len(PLANES)*(p+q)
    fam,_,_=factors(horizon+da)
    f=extend(set.union(*fam.values()),len(PLANES))
    c=extend(pell_projection(horizon+da,2),len(PLANES))
    return {(z,a) for z,a in f&c if horizon<a<=horizon+da}
