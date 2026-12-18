"""Pure Python integer interval check. Restart by rerunning this file.
All real bounds use integers in units 10^-27. No libm transcendental calls.
"""
from fractions import Fraction as F
from pathlib import Path
import math,sys,json,hashlib,concurrent.futures as cf
from functools import lru_cache
here=Path(__file__).resolve().parent
Q=10**27
def const(q):
 x=F(q)*Q
 return x.__floor__(),x.__ceil__()
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def minus(x,y):return x[0]-y[1],x[1]-y[0]
def mul(x,y):
 a,b=x;c,d=y
 p=a*c,b*d,a*d,b*c
 return min(p)//Q,-(-max(p)//Q)
def inv(x):
 assert x[0]>0
 return Q*Q//x[1],-(-Q*Q//x[0])
def mag(x):return max(-x[0],x[1])
def zero(x):return x[0]<=0<=x[1]
def mid(x):
 a=(x[0]+x[1])//2;return a,a
@lru_cache(8192)
def exp1(x):
 assert -8*Q<=x<=8*Q
 # Horner for exp(x/16) through degree 26. Error <= 2/(2^27 27!) < 10^-27.
 l=h=Q
 for k in range(26,0,-1):
    a=l*x;b=h*x
    l,h=Q+min(a,b)//(Q*16*k),Q-(-max(a,b)//(Q*16*k))
 y=l-1,h+1
 for _ in range(4):y=mul(y,y)
 return y
def exp(x):return exp1(x[0])[0],exp1(x[1])[1]
O=(0,0);U=(Q,Q)
class V:
 __slots__=('v','m','g')
 def __init__(s,v,m=None,g=None):
    s.v=v;s.m=v if m is None else m;s.g={} if g is None else g
 def __add__(x,y):
    if type(y)!=V:y=C(y)
    g=x.g.copy()
    for k,b in y.g.items():g[k]=plus(g.get(k,O),b)
    return V(plus(x.v,y.v),plus(x.m,y.m),g)
 __radd__=__add__
 def __neg__(s):return C(0)-s
 def __sub__(x,y):
    if type(y)!=V:y=C(y)
    g=x.g.copy()
    for k,b in y.g.items():g[k]=minus(g.get(k,O),b)
    return V(minus(x.v,y.v),minus(x.m,y.m),g)
 def __rsub__(x,y):return C(y)-x
 def __mul__(x,y):
    if type(y)!=V:y=C(y)
    g={k:mul(a,y.v) for k,a in x.g.items()}
    for k,b in y.g.items():g[k]=plus(g.get(k,O),mul(b,x.v))
    return V(mul(x.v,y.v),mul(x.m,y.m),g)
 __rmul__=__mul__
 def rec(s):
    v=inv(s.v);f=minus(O,mul(v,v))
    return V(v,inv(s.m),{i:mul(f,a) for i,a in s.g.items()})
 def __truediv__(x,y):return x*(y.rec() if type(y)==V else C(1/F(y)))
 def exponential(s):
    v=exp(s.v);return V(v,exp(s.m),{i:mul(v,a) for i,a in s.g.items()})
 def enc(s):
    y=s.m
    for k,a in s.g.items():y=plus(y,mul(a,offsets[k]))
    l,h=max(y[0],s.v[0]),min(y[1],s.v[1])
    assert l<=h
    return l,h
@lru_cache(None)
def C(x):return V(const(x))
third=F(1,3)
def cheb(A,x):
 b=c=C(0);t=2*x
 for a in A[:0:-1]:b,c=a+t*b-c,b
 return A[0]+x*b-c
def patch(p,delta):
 if delta[0]<827*Q//1000:return False
 v=inv(delta);d=delta[1]
 a=max(0,p[1]-2*Q//3);b=max(0,const(2*third)[1]-p[0])
 t=math.isqrt(d*Q)+1
 x=mul(mul(const('1.5'),p),v)
 y=mul(mul(plus(const(4*third),(6*b,6*b)),v),inv((2*p[0],2*p[1])))
 return v[1]*100<121*Q and a*d*t*exp(x)[1]*10<3*Q**4 and b*d*t*exp(y)[1]*10<2*Q**4
def bounds(B):
 global offsets
 offsets=[minus(x,mid(x)) for x in B]
 v=[V(a,mid(a),{i:U}) for i,a in enumerate(B)]
 c,d,z=v[:3]
 w=[b-a for a,b in B]
 dim=3 if stage else 4
 wide=max(range(dim),key=lambda i:w[i]*[30,10,7,2][i])
 if stage:
    z3=z*z*z;p=C(2*third)+z3*c
    if p.v[0]<44*Q//100 or p.v[1]>99*Q//100:
        if p.v[1]<45*Q//100 or p.v[0]>973*Q//1000:return
        return 0 if w[0]*2>w[2] else 2
    X,Y=((2*c-C('.1'))*2,2*z/'1.1'-1) if stage==1 else ((2*c-C('.03'))/'.27',2*z/'.9'-1)
    def poly(a):return z3*c*cheb([cheb(row,Y) for row in a],X)
    R0=C(2*third)+poly(coeff[0])+v[3]
    W0=C(4*third**2)+poly(coeff[1])+v[4]
    A=1-R0;P=1-2*R0+W0
 else:
    p=c;diff=p-C(2*third);A=1-p+diff*z
    P=A*A+v[3]*diff*diff*z*(1-z)
    R0=1-A;W0=1-2*A+P
 u=1-p;h=(-d).exponential();b=1-h;r=p+u*b
 f=h/r
 Y=f*(p*A+u*d);Z=f*(p*P+u*u*b)
 R=1-Y;W=1-2*Y+Z
 rc=R.enc()
 if rc[1]<424*Q//1000:return
 if R.v[0]<=Q//6:return wide
 B0=2+(Y-Z)/R
 if (B0-r).v[0]<=Q//5:return wide
 M=(2-r+2*(r*Y-Z))/(2*(B0-r))
 m=M.enc()
 if m[0]>rc[1] or m[1]<424*Q//1000:return
 delta=1-2*A+2*d-2*M
 de=delta.enc()
 if de[0]>14*Q or de[1]<0:return
 eq=[]
 if stage:
    D=(z*z).rec();eq.append(delta-D)
    if not zero(eq[0].enc()):return
 else:
    if patch(p.v,de):return 'core'
    D=delta
 L=(2*p-r)*D-2*b*(A+u-(P-u*u*h)/r)
 if not zero(L.enc()):return
 J=M*M*(2*B0-3)
 if J.enc()[1]<3873*Q//10000:return
 N=W0-2*R0*u
 if (N-p*u*D).enc()[0]>0:return
 if (p.v[0]*3>2*Q and N.enc()[1]<0) or (p.v[1]*3<2*Q and N.enc()[0]>0):return
 H=D*((p-R0)*(p-R0)+W0-R0*R0)+4*R0*(R0-W0)
 S=f*(p*H+2*((p*(R0-W0)+u*p)*d+u*d*d/2-(p*A+u)*u*b+u*u*d*h))
 V0=(1+2*M)*W-2*M*B0*R+S
 if not zero(V0.enc()):return
 eq.extend([L,V0])
 score=[w[i]*(10*sum(mag(e.g.get(i,O)) for e in eq)+(0 if stage else 3*(mag(delta.g.get(i,O))+mag(J.g.get(i,O))))+1) for i in range(dim)]
 if stage and max(score)<tol*10*Q:
    th=((W+S)*(W+S)/(4*R*(3*R-2*W))).enc()
    return B[:3]+[th,p.enc()]
 return score.index(max(score))
def init(k,data,t):
 global stage,coeff,tol
 stage=k;tol=t
 coeff=[[[C(F(x)) for x in row] for row in a] for a in data]
def join(a,b):
 if not a:return b
 if not b:return a
 return [(min(x,u),max(y,v)) for (x,y),(u,v) in zip(a,b)]
def task(pair):
 i,B=pair;stack=[B];num=0;core=0;count=0;hull=[]
 while stack:
    a=stack.pop();num+=1;r=bounds(a)
    if r==None:continue
    if r=='core':core+=1;continue
    if isinstance(r,list):
        hull=join(hull,r);count+=1;continue
    l,h=a[r];m=(l+h)//2;assert l<m<h
    for x in [(l,m),(m,h)]:stack.append(a[:r]+[x]+a[r+1:])
 return i,num,core,count,hull
def part(x,n):
 l,h=x;return [(l+(h-l)*j//n,l+(h-l)*(j+1)//n) for j in range(n)]
def main(k):
 import itertools,time
 t=time.time()
 def iv(a,b):return const(a)[0],const(b)[1]
 tol=const(['0','.001','.00001','1e-9'][k])[1]
 if k==0:
    args=[part(iv('.45','.973'),32),part(iv(0,'6.91'),32),[iv(0,1)],[iv(0,1)]]
    data=[]
 else:
    data=json.loads((here/f'fit{k-1}.json').read_text())
    e,f=[const(F(x))[1] for x in json.loads((here/f'proof{k-1}.json').read_text())['errors']]
    if k==1:
        assert 14*267**2<10**6
        args=[part(iv('-.2','.3'),8),part(iv(0,'6.91'),8),part(iv('.267','1.1'),4)]
    else:
        h=json.loads((here/f'exact{k-1}.json').read_text())['hull']
        assert h[0][0]>0 and h[2][1]<9*Q//10
        assert 10*h[0][1]*exp(mul(const('1.5'),mul(h[4],mul(h[2],h[2]))))[1]<15*Q**2//10
        args=[part(x,4) for x in h[:3]]
    args.extend([[(-e,e)],[(-f,f)]])
 jobs=[list(b) for b in itertools.product(*args)]
 tag=hashlib.sha256(Path(__file__).read_bytes()+repr((jobs,data,tol)).encode()).hexdigest()
 f=here/'checkpoints'/f'integer{k}-{tag[:12]}.jsonl'
 f.parent.mkdir(exist_ok=True)
 done={}
 if f.exists():
    for l in f.read_text().splitlines():
        try:v=json.loads(l)
        except ValueError:continue
        done[v[0]]=v
 print(k,'restarting at',len(done),'of',len(jobs),flush=True)
 with f.open('a') as log,cf.ProcessPoolExecutor(10,initializer=init,initargs=(k,data,tol)) as pool:
    log.write('\n')
    for a in cf.as_completed([pool.submit(task,(j,x)) for j,x in enumerate(jobs) if j not in done]):
        v=a.result();done[v[0]]=v;log.write(json.dumps(v)+'\n');log.flush()
 assert set(done)==set(range(len(jobs)))
 hull=[]
 for v in done.values():hull=join(hull,v[-1])
 counts=[sum(v[i] for v in done.values()) for i in [1,2,3]]
 assert counts[2 if k else 1]>0
 print(counts,hull,round(time.time()-t,1),flush=True)
 if k==3:
    assert hull[3][0]>=const('.387420806022')[1] and hull[3][1]<=const('.387420806093')[0]
 out=here/f'exact{k}.json'
 out.with_suffix('.tmp').write_text(json.dumps(dict(tag=tag,counts=counts,hull=hull,scale=Q)));out.with_suffix('.tmp').replace(out)
if __name__=='__main__':
 for k in range(4):main(k)
