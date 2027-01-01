"""One native check: recover the oriented information discarded by plane pairing.
No masses or reference catalogue; no alteration to the address generator.
"""
from itertools import product
from reduced_core import pell,occupation

def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]
p,q=pell(2)
def B(i,s):
    t=eye(4)
    t[0][0]=t[i][i]=p
    t[0][i]=2*q*s
    t[i][0]=q*s
    return t
def W(i,j):
    t=matmul(matmul(matmul(B(i,1),B(j,1)),B(i,-1)),B(j,-1))
    return [[v-int(r==c) for c,v in enumerate(row)] for r,row in enumerate(t)]
def prod(a,b):
    return sum(x*y for r,s in zip(a,b) for x,y in zip(r,s))
walls=[W(i,j) for i,j in [(1,2),(2,1),(2,3),(3,2),(3,1),(1,3)]]
G=[[prod(a,b) for b in walls] for a in walls]
def block(a,b):
    return [[sum(a[k]*b[l]*G[2*i+k][2*j+l] for k,l in product(range(2),repeat=2))
             for j in range(3)] for i in range(3)]
H=block((1,1),(1,1));K=block((1,-1),(1,-1));C=block((1,1),(1,-1))
D3=[[0,-1,1],[1,0,-1],[-1,1,0]]
assert H==[[10240+8192*int(i==j) for j in range(3)] for i in range(3)]
assert K==[[-320+1472*int(i==j) for j in range(3)] for i in range(3)]
assert C==[[768*x for x in row] for row in D3]
def bl(a,M,b):
    return sum(a[i]*M[i][j]*b[j] for i in range(len(a)) for j in range(len(b)))
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def minus(a,b):return tuple(x-y for x,y in zip(a,b))
def orient(p,n):
    x=tuple(v for pair in zip(p,n) for v in pair)
    return bl(x,G,x)
def check(P,N):
    U,V=plus(P,N),minus(P,N)
    E=orient(P,N)
    assert 4*E==bl(U,H,U)+bl(V,K,V)+1536*bl(U,D3,V)
    assert E-orient(N,P)==768*bl(U,D3,V)
    return E,bl(U,D3,V)

# The exact block identity is universal; test independent signed occupations.
n=0
for v in product(range(-2,3),repeat=6):
    check(v[:3],v[3:]);n+=1
print("Signed six-slot occupations:",n)
# Canonical P/N placement inherited from the earlier code. The odd term is
# a phase residue, not an unexplained difference in absolute particle masses.
tab=[[0,0,0],[0,0,1],[0,-1,0]]
n=odd=0
for a in range(1,295):
    U=occupation(a)
    for z in range(a+1):
        P=occupation(z);N=minus(U,P)
        E,w=check(P,N)
        assert bl(U,D3,P)==tab[a%3][z%3] and w==2*tab[a%3][z%3]
        mirror=occupation(a-z)
        assert E==orient(mirror,minus(U,mirror))
        rho=lambda k:(k%3)*(3-k%3)
        assert 12*E == (38912*a*a+512*(a-2*z)**2+6720*rho(a)
                       +2944*(rho(z)+rho(a-z))+9216*tab[a%3][z%3])
        odd+=w!=0;n+=1
print("Canonical state checks including mirrors:",n)
print("Nonzero fixed-plane swap defect:",odd)
print("Canonical mirror difference: zero on every state")
print("G paired block H:",H)
print("G odd block K:",K)
print("G mixed block C:",C,"= 768 D3")
print("Residue table U^T D3 P:",tab)
print("PASS: original integer Gram block identity; no physical input")
