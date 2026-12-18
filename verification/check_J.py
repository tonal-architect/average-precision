"""Independent check. Python 3 + NumPy. Entries are (probability mass, positive probability), highest score first."""
import numpy as np
g=np.random.default_rng(512197)
print(np.__version__)
models={'null':[(1.,.4)],'mixed':[(.08,.7),(.12,1.),(.8,.03)],
        'gap':[(.01,0.),(.13,1.),(.79,0.),(.07,1.)]}
def integrate(blocks,scale):
    p=sum(w*y for w,y in blocks)
    x=a=0.
    rs=[]; ds=[]
    for w,y in blocks:
        if y:
            m=round(w*y*scale)
            u=w*(np.arange(m)+.5)/m
            rs.append((a+u*y)/(x+u))
            ds.append(np.full(m,w*y/m/p))
        x+=w; a+=w*y
    r=np.concatenate(rs); d=np.concatenate(ds)
    def front(f): return np.cumsum(d*f)-.5*d*f
    def back(f): return np.cumsum((d*f)[::-1])[::-1]-.5*d*f
    t=front(1); R=front(r)/t; W=front(r*r)/t
    M=sum_np(r*d); T=sum_np(r*r*d)
    J=T-3*M*M+2*M*T+2*sum_np(d*r*((2-r)*R-W))
    B=sum_np(d*((r-M)**2+2*((r-M)*back(r*(1-r)/t)+r*(1-r)*back(r/t))))
    print(scale,p,M,J,B,J/p,flush=True)
    return p,J
sum_np=np.sum
def trial(blocks,n,reps):
    # Sampling sorted labels directly is exact. Conditional on the block counts,
    # within-block sorting is independent of the iid Bernoulli labels.
    out=[]
    rank=np.arange(1,n+1)
    for _ in range(reps//100):
        c=g.multinomial(n,[w for w,y in blocks],size=100)
        prob=np.repeat(np.tile([y for w,y in blocks],100),c.ravel()).reshape(100,n)
        z=g.random(prob.shape)<prob
        k=z.sum(1)
        assert k.min()>0
        out.extend((z.cumsum(1)*z/rank).sum(1)/k)
    return np.array(out)
for name,b in models.items():
    print(name)
    for scale in [500000,2000000]: p,J=integrate(b,scale)
    for n in [2000,20000]:
        f=trial(b,n,20000)
        q=n*(f-f.mean())**2
        print(n,len(f),f.mean(),n*f.var(ddof=1),p*n*f.var(ddof=1),p*q.std()/np.sqrt(len(f)),flush=True)
