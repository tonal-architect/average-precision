# Real-data test 2: credit card fraud (OpenML data id 1597; 284,807 real transactions, 492 frauds).
# Models are trained on the first 40% of transactions in time order; the later 60% is the "population".
import json,sys,io,os,numpy as np
from sklearn.linear_model import LogisticRegression
from sklearn.ensemble import HistGradientBoostingClassifier
from sklearn.preprocessing import StandardScaler
from sklearn.pipeline import make_pipeline
import real1h as H
if not os.path.exists('data/cc.npy'):
    L=open('data/creditcard.arff').read().split('@data',1)[1] if False else None
    with open('data/creditcard.arff') as f:
        for line in f:
            if line.strip().lower()=='@data': break
        A=np.loadtxt((l.replace("'",'').replace('"','') for l in f),delimiter=',',dtype=np.float32)
    np.save('data/cc.npy',A)
A=np.load('data/cc.npy'); A=A[np.argsort(A[:,0],kind='stable')]; X=A[:,1:-1].astype(float); y=A[:,-1].astype(int); print(X.shape,y.sum(),flush=True)
k=int(.4*len(y)); Xt,yt,Xp,yp=X[:k],y[:k],X[k:],y[k:]; print('train frauds',yt.sum(),'population',len(yp),'frauds',yp.sum(),flush=True)
models=(('fraud, boosted trees',slice(None),HistGradientBoostingClassifier(max_iter=100,learning_rate=.05,random_state=0)),('fraud, logistic regression',slice(None),make_pipeline(StandardScaler(),LogisticRegression(max_iter=300))),
        ('fraud, weak model (3 features)',[0,1,2],make_pipeline(StandardScaler(),LogisticRegression(max_iter=300))),('fraud, amount only',[28],make_pipeline(StandardScaler(),LogisticRegression(max_iter=300))))
for nm,cols,m in models:
    m.fit(Xt[:,cols],yt); s=m.predict_proba(Xp[:,cols])[:,1]
    for pi in (yp.mean(),.01,.1): H.test(nm,yp,s,pi,reps=int(sys.argv[1]))
