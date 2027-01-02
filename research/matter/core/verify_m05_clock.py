"""Clock orientation test on the existing beta-III two-shift register.
A diagnostic assignment, not a physical mass or an occupancy selector.
No catalogue, mass data, fitted coefficient or changed address.
"""
from reduced_core import pell
from collections import Counter

def mul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]
def sub(a,b):
    return [[x-y for x,y in zip(row,col)] for row,col in zip(a,b)]
def dot(a,b):
    return sum(x*y for row,col in zip(a,b) for x,y in zip(row,col))
p,q=pell(2)
def boost(i,s):
    t=eye(4)
    t[0][0]=t[i][i]=p
    t[0][i]=2*q*s
    t[i][0]=q*s
    return t
def comm(i,j):
    return mul(mul(mul(boost(i,1),boost(j,1)),boost(i,-1)),boost(j,-1))
cs=[comm(i,j) for i,j in [(1,2),(2,1),(2,3),(3,2),(3,1),(1,3)]]
walls=[sub(c,eye(4)) for c in cs]
G=[[dot(a,b) for b in walls] for a in walls]
assert all(sum(row)==19456 for row in G)
# t=1,2 are the two historical beta-III shift channels.
def unit(c,t):
    return [[c[i//3][j//3]*int(i%3==(j%3+t)%3)-int(i==j)
             for j in range(12)] for i in range(12)]
events=[unit(c,t) for t in (1,2) for c in cs]
G12=[[dot(a,b) for b in events] for a in events]
for i in range(12):
    for j in range(12):
        assert G12[i][j]==(3*G[i%6][j%6]+24 if i//6==j//6 else 12)

# Q is obtained from the Pell state, and its sign chooses the corresponding
# orientation; use the pre-existing filling order xy,zx,yz.
plane_order=(0,2,1)
def ix(n,flip=0):
    return 2*plane_order[n%3]+(n+flip)%2
for i in range(24):
    p,q=pell(i)
    assert p*p-2*q*q==1-2*(i%2)
    assert ix(i)%2 == int(p*p-2*q*q<0)
    assert ix(i+6)==ix(i)
assert sorted(ix(i) for i in range(6))==list(range(6))
def bl(v,H):
    return sum(v[i]*H[i][j]*v[j] for i in range(len(v)) for j in range(len(v)))
def counts(s,L,flip=0):
    q,r=divmod(L,6)
    result=[q]*6
    for i in range(r):
        result[ix(s+i,flip)]+=1
    return result
def explicit(s,L,flip=0):
    v=[0]*6
    for i in range(s,s+L):
        v[ix(i,flip)]+=1
    return v
base=[bl(counts(0,r),G) for r in range(6)]
assert base==[0,4896,14304,30208,53216,82720]
def bump(s,L):
    return int(s%2==1 and L%6 in (2,4))
def block(s,L):
    q,r=divmod(L,6)
    return 116736*q*q+38912*q*r+base[r]+1536*bump(s,L)
for s in range(12):
    for L in range(295):
        v=explicit(s,L)
        assert v==counts(s,L)
        assert bl(v,G)==block(s,L)
        assert bl(counts(s,L,1),G)==block(s+1,L)
print("Contiguous blocks:",12*295)
print("Even-start tail:",base)
print("Odd-start tail:",[bl(counts(1,r),G) for r in range(6)])
def state(z,n,flip=0):
    return bl(counts(0,z,flip)+counts(z,n,flip),G12)
stats=Counter()
for A in range(1,295):
    for z in range(A+1):
        n=A-z
        E=state(z,n)
        assert E==3*(block(0,z)+block(z,n))+24*(z*z+n*n+z*n)
        delta=E-state(n,z)
        assert delta==4608*(bump(z,n)-bump(n,z))
        assert delta in (-4608,0,4608)
        assert (delta!=0)==(A%2==1 and (z if z%2==0 else n)%6 in (2,4))
        assert state(z,n,1)-state(n,z,1)==-delta
        stats[delta]+=1
print("Canonical state/mirror assignments:",sum(stats.values()))
print("Mirror defects:",dict(sorted(stats.items())))
print("All even-A mirrors equal; odd-A split only for the even population mod 6 in {2,4}")
print("Reversing the initial orientation reverses the signed defect, not its magnitude")
# Repeat the *other historical beta-III readout*, which retains n mod 4.
# Within each lane parity is constant. Its three active wall indices have
# equal diagonal and equal off-diagonal entries; reversing the whole chain
# permutes the four lanes and these three positions, preserving the norm.
for lane in range(4):
    ids=[ix(lane+4*k) for k in range(3)]
    assert len(set(ids))==3
    assert all(G[i][j]==(4896 if i==j else 2480) for i in ids for j in ids)
def lane_prefix(lane,k):
    return tuple((k+11-(lane+4*i))//12 for i in range(3))
def lane_state(z,n):
    A=z+n
    total=0
    for lane in range(4):
        P=lane_prefix(lane,z)
        N=tuple(x-y for x,y in zip(lane_prefix(lane,A),P))
        p,n0=sum(P),sum(N)
        total+=3*(2480*(p*p+n0*n0)+2416*(sum(x*x for x in P)+sum(x*x for x in N)))+24*(p*p+n0*n0+p*n0)
        if A<=24:
            v=[0]*12
            for i in range(3):
                w=ix(lane+4*i)
                v[w]=P[i]
                v[w+6]=N[i]
            assert bl(v,G12)==3*(2480*(p*p+n0*n0)+2416*(sum(x*x for x in P)+sum(x*x for x in N)))+24*(p*p+n0*n0+p*n0)
    return total
n=0
for A in range(1,295):
    for z in range(A+1):
        assert lane_state(z,A-z)==lane_state(A-z,z)
        n+=1
print("Four-phase lane mirror checks:",n,"all equal")
print("PASS: original Pell polarity, full 12x12 event norm, exact mirror law")

