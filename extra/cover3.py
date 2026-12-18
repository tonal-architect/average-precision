# final simulation for the paper: 85 curves + the worst-case curve, two seeds, log saved
import json,numpy as np,small; from small import sim,M_of
up=np.array(json.load(open('proved_by_score.json'))); z=1.959964; worst=([(0,.02,.0098),(.02,.06,.0192),(.06,.10,.0186),(.10,.1464,.0210)],.6614)
for seed in (3,17):
    R=np.random.default_rng(seed); small.g=np.random.default_rng(seed+100); shapes=[]
    for _ in range(60):
        a=R.choice([1.,R.uniform(.05,1)]); p=[]
        for _ in range(R.integers(1,4)):
            t0=R.random()*a*R.choice([0,1]); t1=t0 if R.random()<.5 else R.uniform(t0,a); p.append((t0,t1,10**R.uniform(-3.5,.3)))
        shapes.append((p,a))
    shapes+=[([(0,0,k)],a) for k in (.002,.01,.0335,.1,.3) for a in (.15,.4,.66,.9,1.)]
    for n in (10,20,30,50,100,300):
        c=[]
        for p,a in shapes:
            M=M_of(p,a); A,N=sim(n,p,a,4000); e=abs(A-M); c.append((M,(e<=z*np.sqrt(up[min(99,int(M*100))]/N)).mean(),(e<=z*np.sqrt(.38743/N)).mean()))
        c=np.array(c); low=c[c[:,1]<.94]; M=M_of(*worst); A,N=sim(n,*worst,16000); print('seed',seed,'n',n,'score-specific lowest %.4f'%c[:,1].min(),'| under 94%%: %d, at AP'%len(low),np.round(low[:,0],2).tolist(),'| general lowest %.4f'%c[:,2].min(),'| worst curve, general %.4f'%(abs(A-M)<=z*np.sqrt(.38743/N)).mean(),flush=True)
