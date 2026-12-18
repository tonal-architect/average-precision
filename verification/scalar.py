"""Independent scalar checks with integer endpoints in units 10^-36."""
from pathlib import Path
from functools import lru_cache
import json
here=Path(__file__).resolve().parent
Q=10**36
class I:
 def __init__(s,a,b=None):s.l=a;s.h=a if b is None else b
 def __add__(s,t):t=iv(t);return I(s.l+t.l,s.h+t.h)
 __radd__=__add__
 def __neg__(s):return I(-s.h,-s.l)
 def __sub__(s,t):return s+-iv(t)
 def __rsub__(s,t):return -s+t
 def __mul__(s,t):
    t=iv(t);v=(s.l*t.l,s.l*t.h,s.h*t.l,s.h*t.h)
    return I(min(v)//Q,-(-max(v)//Q))
 __rmul__=__mul__
 def inv(s):
    if s.l<=0:raise ZeroDivisionError
    return I(Q*Q//s.h,-(-Q*Q//s.l))
 def __truediv__(s,t):return s*iv(t).inv()
 def __rtruediv__(s,t):return s.inv()*t
 def log(s):return I(logpt(s.l).l,logpt(s.h).h)
def iv(x):
 if isinstance(x,I):return x
 assert type(x)==int
 return I(x*Q)
def series(u):
 # u in [1,2], t <=1/3. Tail at most 3/3^85 < 1/Q
 t=(u-1)/(u+1);t2=t*t;p=t;s=t
 for k in range(3,85,2):
    p=p*t2;s=s+p/k
 return 2*s+I(0,1)
log2=series(iv(2))
@lru_cache(128)
def logpt(x):
 assert x>0
 y=Q;k=0
 while x<y:x*=2;k-=1
 while x>=2*y:y*=2;k+=1
 return series(I(x)/I(y))+k*log2
def witness(filename='witness.json',threshold=3874206*10**29):
 data=json.loads((here/filename).read_text())
 assert data['unit']=='1e-12'
 cuts=data['cut'];ks=data['v on (cut[i-1],cut[i])']
 assert len(cuts)==len(ks) and cuts[-1]<=10**12 and ks[0]>0 and sorted(ks)==ks
 p=S=T=I0=iv(0)
 for b,k in zip(cuts,ks):
    b=I(b*10**24);k=I(k*10**24)
    assert b.l>p.h
    l=((b+k)/(p+k)).log()
    # integrate in w=log((t+k)/(p+k)); S(t)=S+t-p-kw,
    # T(t)=T+t-p-2kw+k*(k/(p+k)-k/(t+k))
    m=k/(p+k);n=k/(b+k);h=m-n
    I0=I0+(S-T+k*(1-m))*l+k*l*l/2+(S-p-k)*h+k*l*n
    S=S+b-p-k*l;T=T+b-p-2*k*l+k*h;p=b
 j=T-3*S*S+2*S*T+2*I0
 assert j.l>threshold
 return [j.l,j.h]
def family():
 stack=[(Q//20,100000*Q)];ct=mx=0
 while stack:
    a,b=stack.pop();ct+=1;x=I(a,b)
    u=(1+x).log();r=x/(1+x);R=1-u/x;W=1+(r-2*u)/x
    A=1+(u*u-2*u*r-r)/x
    try:
        if R.l>0 and (3*R-2*W).l>0:
            upper=(A*A/(4*R*(3*R-2*W))).h
            if upper<353743*10**30:
                mx=max(mx,upper);continue
    except ZeroDivisionError:pass
    c=(a+b)//2;assert a<c<b
    stack.extend([(a,c),(c,b)])
 return [ct,mx]
if __name__=='__main__':
 for name,f in [('witness',witness),('family',family)]:
  result=f();print(name,result,flush=True)
  (here/(name+'-result.json')).write_text(json.dumps(result))

