"""Reproduce the numerical examples in the explanatory monograph with integers and fractions."""
from fractions import Fraction as F
from math import gcd
from functools import reduce
from itertools import product
v=[(1,0)]
for _ in range(24):
 p,q=v[-1];v.append((p+2*q,p+q))
assert v[8]==(577,408)
assert all(p*p-2*q*q==(-1)**i for i,(p,q) in enumerate(v))
assert all(v[i][0]*v[i+1][1]-v[i][1]*v[i+1][0]==(-1)**i for i in range(len(v)-1))
N=lambda n:gcd(v[2*n][0]-1,v[2*n][1])
assert [N(i) for i in range(1,9)]==[2,4,14,24,82,140,478,816]
assert all(gcd(N(a),N(b))==N(gcd(a,b)) for a,b in product(range(1,9),repeat=2))
assert [N(2*k) for k in range(1,5)]==[4,24,140,816]
assert [a for a in range(19,210,30) if gcd(a,210)==1]==[19,79,109,139,169,199]
R=lambda M,X:M*sum(gcd(a,M)==1 for a in range(1,X+1))-X*sum(gcd(a,M)==1 for a in range(1,M+1))
assert 7*R(30,49)==196 and R(210,49)==168 and 7*R(30,7)==28
assert sum([0,0,1])==1 and -1+2*(-1)+4*1==1
def birth(k): return [sum(gcd(k,j)==1 and j%4==r for j in range(4*k)) for r in range(4)]
assert [sum(birth(k)[r] for k in range(1,9)) for r in range(4)]==[13,31,13,31]
assert [(p%10,q%10) for p,q in v[:13]][6]==(9,0)
assert len({((p-2*q)**2%10,(p+2*q)**2%10) for p,q in v[:13:2]})==3
I=[[int(i==j) for j in range(4)] for i in range(4)]
def mm(a,b):return [[sum(a[i][k]*b[k][j] for k in range(len(a))) for j in range(len(a))] for i in range(len(a))]
def sub(a,b):return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]
def T(axis,sgn):
 B=[row[:] for row in I];B[0][0]=B[axis][axis]=3;B[0][axis]=sgn*4;B[axis][0]=sgn*2;return B
planes=[(1,2),(2,1),(2,3),(3,2),(3,1),(1,3)]
walls=[sub(reduce(mm,[T(a,1),T(b,1),T(a,-1),T(b,-1)]),I) for a,b in planes]
inner=lambda a,b:sum(x*y for ar,br in zip(a,b) for x,y in zip(ar,br))
assert walls[0]==[[32,-24,-40,0],[20,-16,-24,0],[12,-8,-16,0],[0,0,0,0]]
assert mm(mm(walls[0],walls[0]),walls[0])==[[0]*4 for _ in range(4)]
G=[[inner(a,b) for b in walls] for a in walls]
assert G==[[4896,4320,2480,3024,2480,2256],[4320,4896,2256,2480,3024,2480],[2480,2256,4896,4320,2480,3024],[3024,2480,4320,4896,2256,2480],[2480,3024,2480,2256,4896,4320],[2256,2480,3024,2480,4320,4896]]
g=F(14712-24,36);assert g==408
H=27+F(408,577)+F(169,4*577)-F(1,577)-F(2,27*408)
assert H==F(22070756,794529)
alpha=137+1/H;mu=1836*(1+H/(2*g*g))
assert alpha==F(3024488101,22070756) and mu==F(66135755417,36018648)
assert (alpha-137)*(mu-1836)==F(3,544)
assert 36018648*(-5896374473)+66135755417*3211265==1
assert all(4+192*z*z+512*z*z*(z-1)+256*z*z*(z-1)**2==(16*z*z-2)**2 for z in range(1,119))
print("All exact monograph examples passed.")
