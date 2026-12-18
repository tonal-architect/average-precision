"""Check Sections 9-10 against the released bounds and simulation records.
Run with Python 3 with assertions enabled. This checks summaries, not coverage.
"""
import json, re
from pathlib import Path
from fractions import Fraction as F
from math import ceil
from decimal import Decimal as D, getcontext
if not __debug__:
    raise SystemExit("Run with assertions enabled")
root=Path(__file__).resolve().parents[1]
getcontext().prec=40
for c,n in zip(["0.5625","0.40","0.39302","0.39038","0.38743"],[865,615,604,600,596]):
    assert ceil(F(c)*(F("1.96")/F("0.05"))**2)==n
    print(c, n)
assert ceil(F("0.38743")*196**2)==14884 and F(9,16)*196**2==21609
assert F('0.38743')/F('0.40') < F('0.985')**2
assert F(9,16)/F('0.40') < F('1.19')**2
assert [596/F(x) for x in ['.5','.1','.05','.01','.001','.0001']]==[1192,5960,11920,59600,596000,5960000]
bounds=json.loads((root/'verification/proved_by_score.json').read_text(),parse_float=D)
assert len(bounds)==100 and max(bounds)==D('.38743')
def interval(B):
    h=D("1.96")*(B/400).sqrt()
    return D(".9")-h,D(".9")+h
def rounded(i):return [x.quantize(D('.001')) for x in i]
general=interval(max(bounds))
assert rounded(general)==[D('.839'),D('.961')]
bins=[]
for j,v in enumerate(bounds):
    a,b=interval(v)
    a=max(a,D(j)/100)
    b=min(b,D(j+1)/100)
    if a<=b: bins.append((a,b))
hull=(bins[0][0],bins[-1][1])
assert rounded(hull)==[D('.848'),D('.942')]
print('General',*general,'score-specific',*hull)
log=(root/'extra/cover3.log').read_text()
C=re.findall(r'seed (\d+) n (\d+) score-specific lowest ([\d.]+).*?general lowest ([\d.]+) \| worst curve, general ([\d.]+)',log)
sizes=[10,20,30,50,100,300]
assert len(C)==12 and {(int(x[0]),int(x[1])) for x in C}=={(s,n) for s in (3,17) for n in sizes}
for i,expected in [(3,'95.03 95.25 95.53 95.05 95.07 95.70'),(2,'83.83 90.28 90.58 93.50 95.00 95.45')]:
    values=[min(D(x[i])*100 for x in C if int(x[1])==n) for n in sizes]
    assert values==list(map(D,expected.split()))
    print('Recorded minima (%)',expected)
for ns,extrema in [([10],['.9753','.9765']),([100,300],['.9489','.9544'])]:
    vals=[D(x[4]) for x in C if int(x[1]) in ns]
    assert [min(vals),max(vals)]==list(map(D,extrema))
for script,prefix,n,low in [('real1','cancer,',36,'97.8'),('real2','fraud,',44,'95.3')]:
    rows=[s for s in (root/'realdata'/(script+'.log')).read_text().splitlines() if s.startswith(prefix)]
    values=[D(x) for s in rows for x in re.findall(r'\b(?:10|30|100|300): ([\d.]+)%',s)]
    assert len(values)==n and min(values)==D(low)
    print(prefix,n,'settings, minimum (%)',low)
assert any('boosted trees' in x and 'true AP 0.566' in x and '100: 95.3% (range +-0.121, needed +-0.116)' in x for x in rows)
print('PASS. Planning arithmetic, example and reported simulation summaries agree.')


