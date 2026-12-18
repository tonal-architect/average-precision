# finite test sets in the rare-positive limit: positives ~ Poisson(n); negatives = Poisson process n dv(t) in recall position; precision of i-th positive = i/(i+#neg above)
import numpy as np
g=np.random.default_rng(7)
def sim(n,pieces,alpha,reps):
    """pieces: list (t0,t1,mass) negatives per positive, mass at t0 if t1==t0 else spread evenly; beyond alpha precision 0.  returns AP-hat, positives"""
    A=np.empty(reps); N=np.empty(reps)
    for k in range(reps):
        m=g.poisson(n)
        while m==0: m=g.poisson(n)
        q=np.sort(g.random(m)); neg=np.concatenate([(a+(b-a)*g.random(g.poisson(n*w))) for a,b,w in pieces]) if pieces else np.zeros(0); neg.sort()
        i=np.arange(1,m+1); p=i/(i+np.searchsorted(neg,q)); A[k]=p[q<alpha].sum()/m; N[k]=m
    return A,N
def M_of(pieces,alpha):
    t=(np.arange(400000)+.5)/400000*alpha; v=np.zeros_like(t)
    for a,b,w in pieces: v+=w*np.clip((t-a)/(b-a),0,1) if b>a else w*(t>=a)
    return (t/(t+v)).mean()*alpha
S={'worst (6 pieces)':([(0,.02,.0098),(.02,.06,.0192),(.06,.10,.0186),(.10,.1464,.0210)],.6614),'paper case k=.0335':([(0,0,.0335)],.63),'score .95, few early negatives':([(0,0,.012)],1.),'score .90, cut at .93':([(0,0,.005)],.93),'score .10':([(0,.2,.4)],.13),'score .3':([(0,0,.02)],.36)}
if __name__!="__main__": S={}
c=1.959964*np.sqrt(.387420807)
for nm,(p,a) in S.items():
    M=M_of(p,a); print(nm,'AP %.4f'%M)
    for n in (10,20,30,50,100,200,500,1000):
        A,N=sim(n,p,a,20000 if n<=200 else 8000); cov=(abs(A-M)<=c/np.sqrt(N)).mean(); print('   n %4d  coverage of guaranteed margin %.4f  bias %+.4f  n*var %.4f'%(n,cov,A.mean()-M,n*A.var()))
