"""Pure arithmetic reference implementation of the consolidated address rules.
No imports from the verification or empirical audit layers.
"""
from itertools import permutations
from fractions import Fraction

def tick(p,q): return p+2*q,p+q
def pell(n):
    p,q=1,0
    for _ in range(n): p,q=tick(p,q)
    return p,q

# All orderings that preserve the two images' native letter counts.
def word_update(u,v): return v+v+u,v+u
def rules():
    u,v=word_update("a","b")
    orders=lambda w: sorted({"".join(p) for p in permutations(w)})
    return {a+"/"+b:{"a":a,"b":b} for a in orders(u) for b in orders(v)}
def substitute(w,rule): return "".join(rule[c] for c in w)
def legal_pairs(rule):
    pairs=set()
    while True:
        new={w[i:i+2] for y in {"a","b"}|pairs for w in [substitute(y,rule)] for i in range(len(w)-1)}
        assert pairs<=new
        if new==pairs: return sorted(new)
        pairs=new

def factor_families(horizon, selected=None):
    families={}
    for name,rule in rules().items():
        if selected is not None and name not in selected: continue
        w={a:a for a in "ab"}
        while min(map(len,w.values()))<horizon:
            w={a:substitute(w[a],rule) for a in "ab"}
        f=set()
        for pair in legal_pairs(rule):
            word="".join(w[a] for a in pair)
            pp=[0]
            for a in word: pp.append(pp[-1]+(a=="a"))
            for A in range(1,horizon+1):
                # Consecutive windows differ by at most one letter count.
                # All counts between extrema of this supertile pair occur.
                counts=[pp[j+A]-pp[j] for j in range(len(word)-A+1)]
                for c in range(min(counts),max(counts)+1):
                    for z in (c,A-c):
                        if z>0: f.add((z,A))
        families[name]=f
    return families

def coordinates(z,n):
    p,q=pell(2)
    return p*z-q*n,n-z
def inverse(r,d): return r+2*d,r+3*d
def occupation(k): return ((k+2)//3,k//3,(k+1)//3)
def read_four(v):
    a,b,c,d=v
    return a+b+c+d,a-b+c-d,a-c,b-d
def signature(z,a):
    P=occupation(z);N=tuple(x-y for x,y in zip(occupation(a),P))
    return tuple((p,n,p,n) for p,n in zip(P,N))

def extend(f):
    r=pell(2)[0] # three rooted planes; one complete cycle is the selected rule
    return {(z+i,a) for z,a in f for i in range(-r,r+1) if 1<=z+i<=a}
def control_strip(horizon):
    p,q=pell(2);s=p+q;r=p
    # floor(q*A/s)>0 in the original definition; exact inequality replaces floor.
    return {(z,a) for a in range(1,horizon+1) if q*a>=s for z in range(1,a+1)
            if -(r+1)*s+1<=s*z-q*a<=r*s}
def construct(horizon=294, selected=None):
    p,q=pell(2);planes=p
    families=factor_families(horizon, selected)
    F=extend(set.union(*families.values()))
    C=control_strip(horizon)
    B=F|C
    dz,dn=planes*q,planes*p;da=dz+dn
    X={(z+dz,a+da) for z,a in B if 2*z>a and 2*(z+dz)<=a+da<=horizon}
    return {'families':families,'F':F,'C':C,'X':X,'intersection':F&C,'consolidated':B|X}
def minimal_order():
    u,v=word_update("a","b")
    return (u+"/"+v[::-1],)

def construct_minimal(horizon=294):
    """Single S family; all-horizon argument in docs/matter/M03.md.
    The original six-family construction remains the independent regression path.
    """
    return construct(horizon, selected=minimal_order())

def future(horizon=294, selected=None):
    p,q=pell(2);next_h=horizon+p*(p+q)
    c=construct(next_h, selected=selected)
    return {(z,a) for z,a in c['intersection'] if a>horizon}

def future_minimal(horizon=294):
    return future(horizon, selected=minimal_order())

def rho(k):
    r=k%3
    return r*(3-r)
def compact_gram(z,a):
    n=a-z;d=n-z
    return 19528*a*a+19480*d*d+8192*(rho(z)+rho(n))
def constant_model():
    d,k=pell(2);x,g=pell(8)
    # Algebraically identical to the existing five-term model, not a new fit.
    H=Fraction(4*d**3+1,4)+Fraction(3*g-4,4*x)-Fraction(k,d**3*g)
    a0=1+g//d;m0=d*d*g//k;s=Fraction(d*d,k*k*g)
    return H,a0+1/H,m0+s*H,s
