# First real-data test, with data sets that ship with scikit-learn (nothing downloaded).
# A model is trained on one part of the data; the rest is the "population". Its true AP at a chosen share of positives is computed
# on the whole population (weighted); then many test sets are drawn from it and we count how often the calculator's range contains the truth.
import json,sys,numpy as np





B=np.array(json.load(open('../extra/proved_by_score.json'))); z=1.959964; g=np.random.default_rng(5)
def ap(y,s,w=None):
    o=np.argsort(-s,kind='stable'); y=y[o]; w=np.ones(len(y)) if w is None else w[o]; tp=np.cumsum(w*y); return (y*w*tp/np.cumsum(w)).sum()/tp[-1]
def rng_(a,n):
    if n<100: h=z*np.sqrt(.38743/n); return a-h,a+h
    m=(np.arange(100000)+.5)/100000; k=np.abs(a-m)<=z*np.sqrt(B[np.minimum(99,(m*100).astype(int))]/n); return (m[k].min(),m[k].max()) if k.any() else (a,a)
def test(name,y,s,pi,reps=3000):
    P=np.where(y==1)[0]; N=np.where(y==0)[0]; w=np.where(y==1,pi/len(P),(1-pi)/len(N)); M=ap(y,s,w); out=[]
    for n1 in [q for q in (10,30,100,300) if q/pi<=200000]:
        n=int(round(n1/pi)); c=c2=0; wid=[]; sd=[]
        for _ in range(reps):
            k=g.binomial(n,pi)
            while k==0: k=g.binomial(n,pi)
            i=np.concatenate([g.choice(P,k),g.choice(N,n-k)]); a=ap(y[i],s[i]+g.normal(0,1e-9,n)); lo,hi=rng_(a,k); c+=lo<=M<=hi; wid.append((hi-lo)/2); sd.append(a)
        out.append('%d: %.1f%% (range +-%.3f, needed +-%.3f)'%(n1,100*c/reps,np.mean(wid),z*np.std(sd)))
    print('%-34s positives %4.1f%%  true AP %.3f | '%(name,100*pi,M)+' | '.join(out),flush=True)
