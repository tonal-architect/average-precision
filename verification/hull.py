# Re-evaluate once on the full hull used by the last paragraph of Section 8.
# No reliance on the union of previously accepted objective enclosures.
import integer_search as m
import json
from fractions import Fraction as F
here=m.here
h=json.loads((here/'exact3.json').read_text())['hull']
e,f=[m.const(F(x))[1] for x in json.loads((here/'proof2.json').read_text())['errors']]
m.init(3,json.loads((here/'fit2.json').read_text()),m.Q)
out=m.bounds(h[:3]+[(-e,e),(-f,f)])
assert type(out)==list
l,u=out[3]
assert m.const('.3874208060237')[1]<=l<=u<=m.const('.3874208060917')[0]
assert all(v[1]-v[0]<m.Q//20000000 for v in [h[0],h[2]])
print('Full hull Theta, integers scaled by 10^27:',l,u)
(here/'hull-result.json').write_text(json.dumps(dict(scale=m.Q,lo=l,hi=u)))
