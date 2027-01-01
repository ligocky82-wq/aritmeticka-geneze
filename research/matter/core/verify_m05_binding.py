"""One targeted check: polarize the historical Gram form at fixed A.
No catalogue, fitted coefficients, energy conversion or changed addresses.
"""
from reduced_core import occupation, compact_gram

# Paired original W3 matrix, reconstructed in verify_m05.py.
# Its diagonal and off-diagonal entries are not fitted.
H=((18432,10240,10240),(10240,18432,10240),(10240,10240,18432))
def bilinear(x,y):
    return sum(x[i]*H[i][j]*y[j] for i in range(3) for j in range(3))
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
def state(z,a):
    P=occupation(z)
    N=sub(occupation(a),P)
    return P,N
def full(z,a):
    P,N=state(z,a)
    n=a-z
    return 3*(bilinear(P,P)+bilinear(N,N))+96*(z*z+n*n+z*n)

def rho(k):
    r=k%3
    return r*(3-r)

# Every pair of states in an isobar at A<=294, including its mirrors.
# Compute the full matrix polarization independently from compact_gram.
states=pairs=ties=0
for a in range(1,295):
    ps=[state(z,a) for z in range(a+1)]
    gs=[full(z,a) for z in range(a+1)]
    for z in range(a+1):
        assert gs[z]==compact_gram(z,a)
        states+=1
    for z in range(a+1):
        P,N=ps[z]
        D=a-2*z
        V=sub(P,N)
        # Precompute H*V for source-dependent term.
        hv=tuple(sum(H[i][j]*V[j] for j in range(3)) for i in range(3))
        for zz in range(z,a+1):
            d=zz-z
            v=sub(ps[zz][0],P)
            # Mdisp = 6 H(v,v) + 96 d^2.
            mdisp=6*(10240*d*d+8192*sum(x*x for x in v))+96*d*d
            coupled=6*sum(x*y for x,y in zip(hv,v))-96*D*d
            delta=gs[zz]-gs[z]
            assert delta==mdisp+coupled
            assert delta==77920*d*(d-D)+8192*(rho(zz)+rho(a-zz)-rho(z)-rho(a-z))
            # The exact order is by asymmetry, not by displacement/overlap.
            asym=abs(a-2*zz)-abs(D)
            assert (delta>0)-(delta<0)==(asym>0)-(asym<0)
            ties+=delta==0 and zz!=z
            pairs+=1
print("Canonical state forms:",states)
print("All unordered isobar pairs including identity:",pairs)
print("Distinct mirror equalities:",ties)
z,a,zz=43,100,50
P,N=state(z,a);v=sub(state(zz,a)[0],P);d=zz-z;D=a-2*z
J=8192*sum(x*(x-1) for x in v)
print("Example A=100, Z=43->50: J =",J,"Delta G =",full(zz,a)-full(z,a))
print("PASS: polarization and exact asymmetry ordering; no physical input")
