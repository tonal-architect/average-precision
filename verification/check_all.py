"""Clean numerical reproduction. Run with python check_all.py in the audit folder.
Copies only required source and input files to a temporary directory. No saved
stage outputs, journals, compiler or Mathlib required. Compares the new answers.
"""
if not __debug__:raise RuntimeError('Run Python with assertions enabled')
import sys,subprocess as sp,tempfile,shutil,json,hashlib
from pathlib import Path
here=Path(__file__).resolve().parent
scripts=['polynomial','scalar','integer_search','parameters','hull','scores']
inputs=['fit0.json','fit1.json','fit2.json','witness.json','witness36.json','witness401.json','bincerts.json','certificate_final.json','proved_by_score.json','table_score.tex']
def main():
 with tempfile.TemporaryDirectory() as d:
    t=Path(d)
    if (here.parent/'table_score.tex').exists():
        assert (here.parent/'table_score.tex').read_bytes()==(here/'table_score.tex').read_bytes()
        assert (here.parent/'extra/proved_by_score.json').read_bytes()==(here/'proved_by_score.json').read_bytes()
    for name in inputs+[k+'.py' for k in scripts]:shutil.copyfile(here/name,t/name)
    for k in scripts:
        print('checking',k,flush=True)
        sp.run([sys.executable,k+'.py'],cwd=t,check=True)
    sp.run([sys.executable,'-c',"""from scalar import witness,Q
a,b=witness('witness36.json',0)
assert a>38735*10**31 and b<38736*10**31
assert witness('witness401.json',0)[0]>38742007*10**28"""],cwd=t,check=True)
    for name in ['exact3.json','hull-result.json','parameters.json','scores-result.json','family-result.json','witness-result.json']:
        a,b=[json.loads((p/name).read_text()) for p in (t,here)]
        if name=='exact3.json':a,b=a['hull'],b['hull']
        assert a==b,name
    print('PASS: fresh numerical reproduction matched the stored outputs')
if __name__=='__main__':main()
