"""Integer Bernstein checks, including both charts, global certificate and all bins."""
import json,re,ast,math
from math import comb,lcm
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
import concurrent.futures as cf
here=Path(__file__).resolve().parent
class P(dict):
 def __init__(s,a):super().__init__(a if isinstance(a,dict) else {(0,0,0):a})
 def __add__(s,b):
    t=P(s)
    for k,v in P(b).items():t[k]=t.get(k,0)+v
    return t
 __radd__=__add__
 def __mul__(s,b):
    t=P({})
    for (i,j,k),a in s.items():
     for (x,y,z),v in P(b).items():
        if a*v:t[i+x,j+y,k+z]=t.get((i+x,j+y,k+z),0)+a*v
    return t
 __rmul__=__mul__
 def __neg__(s):return s*(-1)
 def __sub__(s,b):return s+-P(b)
 def __rsub__(s,b):return -s+b
 def __pow__(s,n):return P(1) if n==0 else s*(s**(n-1))
 def d(s,j):
    return P({tuple(x-(k==j) for k,x in enumerate(m)):v*m[j] for m,v in s.items() if m[j]})
 def sub(s,X,Y,Z):
    return sum((v*X**i*Y**j*Z**k for (i,j,k),v in s.items() if v),P(0))
x,w,r=[P({m:1}) for m in [(1,0,0),(0,1,0),(0,0,1)]]
@lru_cache(None)
def matrix(n,kind):
 # 0 power->Bernstein, 1,2 left/right de Casteljau at 1/2
 D=lcm(*(comb(n,j) for j in range(n+1))) if not kind else 2**n
 A=np.zeros((n+1,n+1),dtype=object)
 for i in range(n+1):
    for j in range(i+1):
        A[i,j]=D*comb(i,j)//(comb(n,j) if not kind else 2**i)
 if kind==2:A=A[::-1,::-1]
 return A,D
def change(B,axis,kind):
 A,d=matrix(B.shape[axis]-1,kind)
 return np.moveaxis(np.tensordot(A,B,axes=(1,axis)),0,axis),d
def bern(p):
 deg=[max(k[i] for k in p) for i in range(3)]
 D=lcm(*(v.denominator for v in p.values()))
 B=np.zeros([n+1 for n in deg],dtype=object)
 for k,v in p.items():B[k]=int(v*D)
 for i in range(3):
    B,d=change(B,i,0);D*=d
 return B,D
def verify(B,budget):
 stack=[(B,0)];count=0
 while stack:
    A,d=stack.pop();count+=1
    if min(A.flat)>=0:continue
    if d>=75 or count>budget or min(A[::max(1,A.shape[0]-1),::max(1,A.shape[1]-1),::max(1,A.shape[2]-1)].flat)<0:return 0
    i=max((i for i in range(3) if A.shape[i]>1),key=lambda i:max(abs(np.diff(A,axis=i)).flat))
    for k in (1,2):stack.append((change(A,i,k)[0],d+1))
 return count
def one(task):
 idx,raw,targets=task
 f=here/f'score{idx}.json'
 u=P({ast.literal_eval(k):F(v) for k,v in raw.items()})
 H=u+u.d(0)*(r-x)+u.d(1)*(r*r-w)+u.d(2)*r*(1-r)-2*r*((2-r)*x-w)
 ns=[]
 for W,R in [(x*x+w*x*(1-x),r*x),(x*x+w*(1-r)*x*(1-x),x+r*x*(1-x))]:
    for p in [H,-u.d(2)]:
        n=verify(bern(p.sub(x,W,R))[0],200000)
        assert n,(idx,len(ns))
        ns.append(n)
 T=(u+w*(1+2*x)-3*x*x).sub(x,x*x+w*x*(1-x),P(0))
 bins={}
 for j,a in enumerate(targets):
    if idx==19 and j>0:break
    pp=T if idx==19 else T.sub((j+x)*F(1,100),w,r)
    A,D=bern(a-pp)
    n=verify(A,10000)
    if n:bins[j]=n
 result=dict(index=idx,chart_counts=ns,certified=bins)
 f.with_suffix('.tmp').write_text(json.dumps(result));f.with_suffix('.tmp').replace(f)
 return result
if __name__=='__main__':
 polys=json.loads((here/'bincerts.json').read_text());assert len(polys)==19
 C=json.loads((here/'certificate_final.json').read_text());assert F(C['bound'])==F('.39038')
 polys.append(C['coefficients of x^i w^j r^k'])
 targets=json.loads((here/'proved_by_score.json').read_text(),parse_float=F)
 assert len(targets)==100
 used={}
 with cf.ProcessPoolExecutor(8) as pool:
    for out in pool.map(one,[(i,p,targets if i<19 else [F('.39038')]) for i,p in enumerate(polys)]):
        i=out['index'];print(i,out['chart_counts'],len(out['certified']),flush=True)
        if i==19:assert 0 in out['certified']
        else:
            for j in out['certified']:used[j]=i
 for j,a in enumerate(targets):
    y=F(j+1,100);b=min(y,F(3,4))
    if a>=F('.38743'):used[j]='sharp'
    if a>=(2*y-3*y*y if j<25 else F(3,2)*b-b*b):used[j]='Jiang'
 assert len(used)==100,set(range(100))-set(used)
 cells=re.findall(r'(\d\.\d\d)--(\d\.\d\d) & (\d\.\d+)',(here/'table_score.tex').read_text())
 assert len(cells)==20
 assert sorted((F(a),F(b)) for a,b,v in cells)==[(F(i,20),F(i+1,20)) for i in range(20)]
 for a,b,v in cells:assert max(targets[int(F(a)*100):int(F(b)*100)])<=F(v)
 (here/'scores-result.json').write_text(json.dumps(used,sort_keys=True))
 print('All 100 subintervals and 20 table cells verified.')
