import json,numpy as np
from scalar import here,witness,Q
K='v on (cut[i-1],cut[i])'
data=json.loads((here/'witness.json').read_text())
a=np.array(data['cut'])*1e-12
v=np.array(data[K])*1e-12
m=(np.append(0,a[:-1])+a)/2
def make(n,power):
 b=np.append(a[-2]*(np.arange(1,n)/float(n-1))**power,a[-1])
 t=(np.append(0,b[:-1])+b)/2
 k=np.interp(t,np.append(0,m),np.append(0,v));k[-1]=v[-1]
 return b,k
def J(b,k):
 # fast candidate comparison only
 a=np.append(0,b[:-1]);w=np.log1p((b-a)/(a+k))
 u=k/(a+k);f=k/(b+k)
 S=np.cumsum(b-a-k*w);T=np.cumsum(b-a-2*k*w+k*(u-f))
 s=np.append(0,S[:-1]);t=np.append(0,T[:-1])
 I=((s-t+k*(1-u))*w+k*w*w/2+(s-a-k)*(u-f)+k*w*f).sum()
 return T[-1]-3*S[-1]**2+2*S[-1]*T[-1]+2*I
def save(b,k):
 n=len(b);fn=f'witness{n}.json'
 arr=lambda x:list(map(int,np.round(x*1e12)))
 (here/fn).write_text(json.dumps({'cut':arr(b),K:arr(k),'unit':'1e-12'}))
 lo,hi=witness(fn,0)
 print(n,lo/Q,hi/Q,flush=True)
 (here/f'witness{n}-result.json').write_text(json.dumps([lo,hi]))
 return lo,hi
if __name__=='__main__':
 for n in [401,36]:
    b,k=max((make(n,p) for p in np.arange(2.6,4.61,.025)),key=lambda z:J(*z))
    lo,hi=save(b,k)
    if n==401:assert lo>38742007*10**28
    else:assert lo>38735*10**31 and hi<38736*10**31
