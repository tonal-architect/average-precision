"""Exact rational verification. No reliance on accuracy of least squares.
X,Y are normalized c,z coordinates. All polynomial coefficients are Fractions.
Conversion matrices use scaled integers to avoid expensive gcds.
"""
from fractions import Fraction as F
import numpy as np,math,json,sys
from pathlib import Path
from functools import lru_cache
here=Path(__file__).resolve().parent
class P(dict):
 def __init__(self,x):
    super().__init__(x if isinstance(x,dict) else {(0,0):F(x)})
 def __add__(self,b):
    a=P(self)
    for ij,v in P(b).items(): a[ij]=a.get(ij,0)+v
    return a
 __radd__=__add__
 def __neg__(self): return P({k:-v for k,v in self.items()})
 def __sub__(self,b):return self+-P(b)
 def __rsub__(self,b):return -self+b
 def __mul__(self,b):
    a=P({})
    for (i,j),v in P(b).items():
     if v:
      for (k,l),w in self.items():
       if w:a[i+k,j+l]=a.get((i+k,j+l),0)+w*v
    return a
 __rmul__=__mul__
 def __pow__(self,n):return P(1) if n==0 else self*(self**(n-1))
 def d(self,k):return P({(i-(k==0),j-(k==1)):v*(i,j)[k] for (i,j),v in self.items() if (i,j)[k]})
def cheb(x,n):
 a=[P(1),x]
 for i in range(2,n):a.append(2*x*a[-1]-a[-2])
 return a
@lru_cache(None)
def mat(n,N,i):
 # x=(2i+1-N+t)/N on strip i. x^k in T_j(t), scaled by (2N)^n
 a=np.zeros((n,n),dtype=object)
 a[0,0]=(2*N)**n
 for k in range(1,n):
    for j in range(k):
        v,r=divmod(a[k-1,j],2*N); assert r==0
        a[k,j]+=2*(2*i+1-N)*v
        a[k,j+1]+=v
        a[k,abs(j-1)]+=v
 return a
def ranges(p,nx,ny):
 m=max(i for i,j in p)+1;n=max(j for i,j in p)+1
 d=math.lcm(*(v.denominator for v in p.values()))
 a=np.zeros((m,n),dtype=object)
 for (i,j),v in p.items():a[i,j]=v.numerator*(d//v.denominator)
 den=d*(2*nx)**m*(2*ny)**n
 for i in range(nx):
    b=mat(m,nx,i).T@a
    for j in range(ny):
        q=b@mat(n,ny,j)
        v=q[0,0]; e=sum(abs(x) for x in q.flat)-abs(v)
        yield F(v-e,den),F(v+e,den)
def prove(idx):
 x=P({(1,0):F(1)});y=P({(0,1):F(1)})
 a,b,h=map(F,('-.2','.3','1.1') if idx==0 else ('-.12','.15','.9'))
 c=(a+b)/2+(b-a)/2*x; z=h/2*(1+y)
 def poly(A):
    T=cheb(x,len(A));U=cheb(y,len(A[0]))
    return c*sum(t*sum(u*F(f) for u,f in zip(U,row)) for t,row in zip(T,A))
 A,B=map(poly,json.loads((here/f'fit{idx}.json').read_text()))
 r=F(2,3)+c*z**3; R=F(2,3)+A*z**3
 g=B-F(2,3)*(A+c)-z**3*A*c
 def row(U,rhs):
    uc=U.d(0)*(2/(b-a));uz=U.d(1)*(2/h)
    forcing=z**3*(U-rhs+uc*g*z**2+R*z**2*(3*U+z*uz))
    t=uc*z**2
    return forcing,-r*t+z**5*(3*U+z*uz),t
 d1,u,v=row(A,c);d2,w,s=row(B,F(4,3)*c+z**3*c**2)
 e,f=map(F,[('5.4e-4','2.4e-4'),('6.2e-7','2.4e-7'),('1.1e-10','3.5e-11')][idx])
 for nx,ny in [(2,8),(4,16),(8,32)]:
    cells=[]
    for A1,A2,M,N,C,D in zip(*(ranges(p,nx,ny) for p in (d1,d2,1+u,1+s,v,w))):
        sup=lambda q:max(map(abs,q))
        cells.append((M[0],N[0],sup(A1),sup(A2),sup(C),sup(D)))
    E,G=map(F,[['657867647476479/1250000000000000000', '22544496420587299/100000000000000000000'], ['6019997278864519/10000000000000000000000', '564451678501169/2500000000000000000000'], ['5222709777114767/50000000000000000000000000', '3357708361449493/100000000000000000000000000']][idx])
    assert 0<E<=e and 0<G<=f
    rows=[[m,n,m*E-a-c*G,n*G-b-d*E] for m,n,a,b,c,d in cells]
    mins=list(map(min,zip(*rows)))
    print(idx,nx,ny,'diagonal and safety minima',list(map(float,mins)),flush=True)
    if mins[0]>=F('.40') and mins[1]>=F('.99') and min(mins)>0:
        out=here/f'proof{idx}.json'
        out.with_suffix('.tmp').write_text(json.dumps(dict(grid=[nx,ny],errors=[str(E),str(G)],strip_bounds=[[str(x) for x in row] for row in rows])))
        out.with_suffix('.tmp').replace(out)
        return
 raise ArithmeticError('bounds failed')
for i in range(3):prove(i)

