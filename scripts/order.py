"""Write scripts/order.txt: all project modules in dependency order (audit files last)."""
import re,glob
src={f[:-5].replace('/','.'):open(f,encoding='utf-8').read() for f in glob.glob('FH/**/*.lean',recursive=True)}
src|={f[6:-5]:open(f,encoding='utf-8').read() for f in glob.glob('audit/*.lean') if 'AxiomReport' not in f}
dep={x:sorted(set(re.findall(r'^\s*(?:public )?import (\S+)',t,re.M))&set(src)) for x,t in src.items()}
out=[];st={}
def go(x):
    s=[(x,iter(dep[x]))]; st[x]=1
    while s:
        y=next(s[-1][1],None)
        if y is None: out.append(s.pop()[0])
        elif y not in st: st[y]=1; s.append((y,iter(dep[y])))
for x in sorted(src,key=lambda x:(not x.startswith('FH.'),x)):
    if x not in st: go(x)
assert len(out)==len(src); open('scripts/order.txt','w').write('\n'.join(out)+'\n'); print(len(out),'modules')
