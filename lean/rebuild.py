"""Pass the existing Mathlib parent packages folder and a new build folder.
The only project input is the source folder AvgPrec beside this script.
"""
from pathlib import Path
import os,subprocess as sp,sys,json,hashlib,time
here=Path(__file__).resolve().parent
pk=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
env=os.environ.copy()
libs=[pk/x/'.lake/build/lib/lean' for x in 'mathlib batteries aesop Qq proofwidgets importGraph LeanSearchClient plausible Cli'.split()]
assert (libs[0]/'Mathlib.olean').is_file()
env['LEAN_PATH']=os.pathsep.join(map(str,[out]+libs))
env['LEAN_NUM_THREADS']='6'
def lean(*args):
 return sp.run(['lean',*args],cwd=here,env=env,stdout=sp.PIPE,stderr=sp.STDOUT)
v=lean('--version')
assert v.returncode==0 and b'4.36.0' in v.stdout
print(v.stdout.decode(),flush=True)
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def save(f,x):
 t=f.with_suffix('.tmp');t.write_text(json.dumps(x,indent=2));t.replace(f)
manifest=out/'state.json'
state={}
if manifest.exists():state=json.loads(manifest.read_text())
elif out.exists():assert not list(out.iterdir())
(out/'AvgPrec').mkdir(parents=True,exist_ok=True)
logs=here/'lean-logs';logs.mkdir(exist_ok=True)
record=dict(lean=v.stdout.decode().strip(),mathlib=sp.check_output(['git','-C',str(pk/'mathlib'),'rev-parse','HEAD']).decode().strip(),modules=state)
for name in 'Poly PolySound CertDefs Cert3Data Defs Running Upper CertGlue Cert3 Audit Lower Density LeanCheck'.split():
 stem=name if name=='LeanCheck' else 'AvgPrec/'+name
 src=here/(stem+'.lean');obj=out/(stem+'.olean')
 if name in state:
    assert state[name]['source']==sha(src) and state[name]['object']==sha(obj)
    continue
 print('building',name,flush=True)
 t=time.time()
 p=lean('-o',str(obj),'-i',str(obj.with_suffix('.ilean')),stem+'.lean')
 (logs/(name+'.log')).write_bytes(p.stdout)
 if p.returncode:
    print(p.stdout.decode('utf8','replace')[-1600:]);sys.exit(1)
 state[name]=dict(source=sha(src),object=sha(obj),exit=p.returncode,seconds=round(time.time()-t,1),warnings=p.stdout.count(b'warning:'))
 save(manifest,state);save(logs/'manifest.json',record)
 print('saved',name,state[name]['seconds'],flush=True)
