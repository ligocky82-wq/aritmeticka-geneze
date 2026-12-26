"""Independent finite checks with no measured inputs or float arithmetic."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import re
src = Path(__file__).with_name('AritmetickaGeneze.lean').read_text()
assert not re.search(r'\b(sorry|admit|native_decide|axiom|obsN|obsD|alphaRefN|alphaRefD)\b',src)
assert src.startswith('import AritmetickaGeneze.Book')
for module in Path(__file__).with_name('AritmetickaGeneze').glob('*.lean'):
    code = re.sub(r'/-.*?-/|--[^\n]*','',module.read_text(),flags=re.S)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|obsN|obsD|alphaRefN|alphaRefD)\b',code),module
src=Path(__file__).with_name('AritmetickaGeneze').joinpath('Root.lean').read_text()+src
v=[(1,0)]
for n in range(25):
    p,q=v[-1]
    assert p*p-2*q*q==(-1)**n
    v.append((p+2*q,p+q))
d,k=v[2]
x,y=v[8]
px,py=v[7]
period=next(i for i,(p,q) in enumerate(v[1:],1) if (p%10,q%10)==(1,0))
ph=[((p-2*q)**2%10,(p+2*q)**2%10) for p,q in v[:period:2]]
assert ph==[(1,1),(1,9),(9,1)]*2
m=len(set(ph))
lift=period//m
cube=m**3
def matrix(n,f):
    return [[f(i,j) for j in range(n)] for i in range(n)]
def eye(i,j):return int(i==j)
def block(a,s):
    return matrix(4,lambda i,j:d if i==j and i in (0,a) else s*k*k if (i,j)==(0,a) else s*k if (i,j)==(a,0) else eye(i,j))
def mul(A,B):return [[sum(u*v for u,v in zip(row,col)) for col in zip(*B)] for row in A]
def flat(A):return sum(A,[])
def dot(a,b):return sum(i*j for i,j in zip(a,b))
walls=[]
for a,b in [(1,2),(2,1),(2,3),(3,2),(3,1),(1,3)]:
    C=mul(mul(block(a,1),block(b,1)),mul(block(a,-1),block(b,-1)))
    D=matrix(4,lambda i,j:C[i][j]-eye(i,j))
    walls.append(flat(D))
    for t in (1,2):
        def S(i,j):return int(i%m==(j+t)%m)
        geo=flat(matrix(period,lambda i,j:D[i//m][j//m]*S(i,j)))
        phase=flat(matrix(period,lambda i,j:eye(i//m,j//m)*(S(i,j)-eye(i%m,j%m))))
        full=flat(matrix(period,lambda i,j:C[i//m][j//m]*S(i,j)-eye(i,j)))
        assert [dot(geo,geo),dot(phase,phase),dot(geo,phase),dot(full,full)]==[14688,24,0,14712]
mat=list(map(int,re.findall(r'\d+',src.split('def gram6 :')[1].split('!![')[1].split(']')[0])))
assert mat==[dot(i,j) for i,j in product(walls,repeat=2)]
omega=mat[0]
g=F(dot(full,full)-dot(phase,phase),m*lift*m)
assert g==y==408 and lift==4 and cube==27
H=cube+g/x+F(py,lift*x)+F(px*g-x*py,x)+F(px**2-2*py**2-x**2+2*g*g,cube*g)
alpha=1+g/m+1/H
ratio=F(k**3,d*omega)/(1+H/(2*g*g))
assert (H,alpha,ratio)==(F(22070756,794529),F(3024488101,22070756),F(36018648,66135755417))
print('36 Gram entries, 12 events, period',period,'lift',lift,'cube',cube,'g',g,'H',H,'alpha^-1',alpha,'me/mp',ratio)
scale=F(d*d,k*k*y)
assert scale==F(3,544)==(alpha-137)*(1/ratio-1836)
assert scale/(alpha-137)==1/ratio-1836 and scale/(1/ratio-1836)==alpha-137
print('Joint model invariant',scale)
