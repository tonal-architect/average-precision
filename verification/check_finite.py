"""Integer enclosures of the c2 route in RESULT.md, independent of es2.py.
All quantities through return are integers. Only the printed illustrations use floats.
"""
from math import isqrt, sqrt, acosh
from fractions import Fraction as F
Q=10**14
def ceilroot(v):
    return isqrt(v-1)+1 if v else 0
def bounds(n):
    # t and R scaled by Q. Floor t for each term, upper = floor+1.
    R=[0]*(n+1)
    lo=hi=dl=du=L=U=0
    for j in range(n,0,-1):
        low=high=0
        num=j*Q
        for N in range(1,n+1):
            t=num//((j+N)*(j+N-1))
            r=R[N]
            a=N*t*(t+2*r)
            b=N*(t+1)*(t+1+2*(r+n-j))
            if a>low: low=a
            if b>high: high=b
            R[N]=r+t
        lo+=low; hi+=high
        dl+=L*L; du+=U*U
        if j>1:
            d=(2*j-1)*Q-isqrt(4*j*(j-1)*Q*Q)
            L+=d-1; U+=d
    # dl,du are scaled by Q^2 and not yet divided by n
    l=isqrt(dl//n); u=ceilroot((du+n-1)//n)
    def C(a,b):
        return F(a,n*Q*Q)+F(n*(Q//2+b),(n-1)*Q)**2
    return C(lo,l),C(hi,u)
for n in [2,3,5,7,10,20,30,50,100,300,1000,8300,8500]:
    a,b=bounds(n)
    beta=(acosh(n+1)-1+(n+1)/(n+1+sqrt(n*n+2*n)))/(2*n)
    k=sqrt(20*float(b)/n)
    print(n,int(a*10**7),int(b*10**7)+1,beta,k,k+beta,flush=True)
# Deterministic ordering witness
seq=[0]+[1]*4+[0]*4987+[1]
def ap(x):
    return sum((F(j,i) for j,i in enumerate((i for i,z in enumerate(x,1) if z),1)),F(0))/sum(x)
f=ap(seq)
s=5*sum(w*(f-ap(seq[:i]+seq[i+1:]))**2 for i,w in [(0,1),(1,4),(5,4987),(4992,1)])
assert s>F(1,2)
print(s,float(s))
