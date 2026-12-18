"""Reconstruct curve numbers independently from the final enclosing hull.
Use the certified head polynomial and the flat-piece endpoint identities
to reconstruct R0,W0 and the endpoint values.
"""
import json
import integer_search as m
from integer_search import V,C,Q,F,here
hull=json.loads((here/'exact3.json').read_text())['hull']
c,d,z,th,p=map(V,hull)
delta=(z*z).rec()
h=(-d).exponential();u=1-p;r=1-u*h
A,B=json.loads((here/'fit2.json').read_text())
e,f=[m.const(F(x))[1] for x in json.loads((here/'proof2.json').read_text())['errors']]
X=(2*c-C('.03'))/'.27';Y=2*z/'.9'-1
def poly(a):return z*z*z*c*m.cheb([m.cheb([C(F(x)) for x in row],Y) for row in a],X)
R0=C(F(2,3))+poly(A)+V((-e,e))
W0=C(F(4,9))+poly(B)+V((-f,f))
R=(p*h*R0+(1-h)-u*h*d)/r
W=(p*h*W0+(1-h)-u*h*(2*d-(r-p)))/r
M=R0+d-(1+delta)/2
alpha=M/R;q=alpha*p*h/r
J=M*M*(3-2*W/R)
assert J.v[0]<=th.v[1] and J.v[1]>=th.v[0]
out={}
for name,v,s in [('q1',q,'.146366'),('alpha',alpha,'.661404'),('rho',p,'.680970'),('delta',delta,'1.735124'),('M',M,'.529977'),('r_end',r,'.906064')]:
 lo,hi=v.v;center=m.const(s)[0];out[name]=v.v
 print(name,lo/Q,hi/Q,s)
 assert center-Q//2000000<lo<=hi<center+Q//2000000
# tau = d + log(r/p). Compare against exp bounds by bisection.
a,b=0,7*Q
while b-a>10**10:
 t=(a+b)//2
 if m.exp1(t)[1]<(r/p).v[0]:a=t
 else:b=t
lo=a
a,b=0,7*Q
while b-a>10**10:
 t=(a+b)//2
 if m.exp1(t)[0]>(r/p).v[1]:b=t
 else:a=t
out['tau']=(lo+d.v[0],b+d.v[1])
print('tau',[x/Q for x in out['tau']])
assert out['tau'][1]-out['tau'][0]<Q//5000000
(here/'parameters.json').write_text(json.dumps(dict(scale=Q,values=out)))

