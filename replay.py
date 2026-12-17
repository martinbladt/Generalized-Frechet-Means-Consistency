"""Compile a pinned native PHI1 import graph with standard Lean kernel checking.
Run on a fresh build directory for the release replay. The incremental mode
is only a development convenience, and never serves as a clean replay."""
import sys,os,hashlib,subprocess,json,time,graphlib,concurrent.futures as cf
from pathlib import Path
from prepare_setup432 import default_roots,SetupResolver,parse_header
R=Path(__file__).resolve().parent
src=R/'src'
out=Path(os.environ.get('PHI_BUILD',str(R/'build'))).resolve()
for name in ['lib','log','receipt','temp']: (out/name).mkdir(exist_ok=True,parents=True)
m=Path(os.environ['MATHLIB']).resolve()
L=Path(os.environ['LEAN_SYSROOT']).resolve()
lean=L/'bin/lean'
sha=lambda x:hashlib.sha256(x.read_bytes()).hexdigest()
def git(p): return subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()
assert __debug__ and git(m)=='905b95818eb32af7874a58b427f50c1711a5e96c'
assert sha(lean)=='e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550'
pins=json.loads((R/'deps.json').read_text())
assert json.loads((m/'lake-manifest.json').read_text())==pins
for p in pins['packages']: assert git(m/'.lake/packages'/p['name'])==p['rev']
S,A=default_roots(src,m,L,out/'lib')
res=SetupResolver(S,A,cross_check_ilean=False)
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,A)),LD_LIBRARY_PATH=str(L/'lib/lean'))
names={'.'.join(p.relative_to(src).with_suffix('').parts):p for p in src.rglob('*.lean')}
needs={}
def add(t):
 if t in needs:return
 needs[t]=set(e.module for e in parse_header(names[t]).imports if e.module in names)
 for a in needs[t]: add(a)
for name in sys.argv[1:] or sorted(m for m in names if m.startswith('PHI1Paper.Audits.')):add(name)
rank={}
def prioritize(t,level):
 if t in rank and level<=rank[t]:return
 rank[t]=level
 for x in needs[t]:prioritize(x,level+1)
for t in needs: prioritize(t,0)
def target(t):return (out/'lib'/Path(*t.split('.'))).with_suffix('.olean')
def build(t):
 p=names[t]; o=target(t); o.parent.mkdir(exist_ok=True,parents=True)
 receipt=out/'receipt'/(t+'.json')
 log=out/'log'/(t+'.log')
 if os.environ.get('DEV_REUSE') and receipt.exists() and o.exists() and o.stat().st_mtime_ns>max([p.stat().st_mtime_ns]+[target(x).stat().st_mtime_ns for x in needs[t]]):
  d=json.loads(receipt.read_text())
  if d['source']==sha(p) and d['code']==0 and d['olean']==sha(o): return 'reuse'
 mark=time.monotonic()
 srcsha=sha(p)
 setup,_=res.prepare(t)
 sp=out/'temp'/(t+'.json');sp.write_text(json.dumps(setup))
 with log.open('w') as dest:
  result=subprocess.run([str(lean),'-j1','-Dbackward.privateInPublic=true','-DElab.async=false','--setup',str(sp),'-o',str(o),str(p)],env=env,cwd=src,stdout=dest,stderr=subprocess.STDOUT)
 sp.unlink()
 assert srcsha==sha(p)
 d=dict(module=t,source=srcsha,code=result.returncode,log=sha(log),olean=sha(o) if not result.returncode else None,seconds=round(time.monotonic()-mark,2),imports=sorted(needs[t]))
 receipt.write_text(json.dumps(d,indent=1)+'\n')
 if result.returncode:raise RuntimeError(t+'\n'+log.read_text()[-5000:])
 return d['seconds']
jobs=int(os.getenv('JOBS','1'))
sorter=graphlib.TopologicalSorter(needs);sorter.prepare()
pending=[];active={};failed=[];count=0
with cf.ThreadPoolExecutor(jobs) as ex:
 while sorter.is_active():
  pending.extend(sorter.get_ready());pending.sort(key=lambda x:(rank[x],x))
  while pending and len(active)<jobs:
   t=pending.pop();active[ex.submit(build,t)]=t
  if not active:break
  for future in cf.wait(active,return_when=cf.FIRST_COMPLETED)[0]:
   t=active.pop(future)
   try:
    result=future.result()
    count+=1
    if result!='reuse':print(count,len(needs),t,result,flush=True)
    sorter.done(t)
   except Exception as e:
    print('FAIL',t,repr(e)[:5000],flush=True)
    failed.append(t)
print('Completed',count,'of',len(needs),'failed',failed,flush=True)
if failed or count!=len(needs):sys.exit(1)
