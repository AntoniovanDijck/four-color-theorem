"""Reads the scripts from Gonthier's present*.v, and the configurations from the Lean port.

FOURCOLOR is a clone of rocq-community/fourcolor, and LEAN4CT one of corun1024/4ct.
"""
import os,re,sys
D=os.environ['FOURCOLOR']+'/theories/proof/'
TOK=re.compile(r"""\s*(?:
 (?P<pcase>Pcase)\s*(?P<lab>\w+)?\s*:\s*(?P<loc>s|h|f1|f2|f3)\[(?P<j>\d+)\]\s*(?P<op><=|>)\s*(?P<k>\d+)\s*\.
|(?P<sim>Similar\s+to)\s*(?P<mir>\*)?\s*(?P<ref>\w+)\[(?P<rot>\d+)\]\s*\.
|(?P<red>Reducible)\s*\.
|(?P<hub>Hubcap)(?P<caps>(?:\s*\$\[\d+(?:,\s*\d+)?\]<=\(?-?\d+\)?)+)\s*\$\s*\.
)""",re.X)
def script(n):
    t=open(D+f'present{n}.v').read()
    t=re.sub(r'\(\*.*?\*\)','',t,flags=re.S)
    t=t[t.index('Presentation red.')+len('Presentation red.'):t.index('Qed.')]
    pos=0;steps=[]
    while t[pos:].strip():
        m=TOK.match(t,pos)
        if not m: raise SystemExit(f'{n}: {t[pos:pos+120]!r}')
        steps.append(m);pos=m.end()
    it=iter(steps)
    sys.setrecursionlimit(100000)
    def go(ctx):
        m=next(it)
        if m['pcase']:
            i=['s','h','f1','f2','f3'].index(m['loc'])
            l=go(ctx)
            r=go([m['lab']]+ctx)
            return ('S',i,int(m['j'])-1,int(m['k']),m['op']=='<=',l,r)
        if m['sim']: return ('M',ctx.index(m['ref']),int(m['rot']),bool(m['mir']))
        if m['red']: return ('R',)
        caps=[]
        for a,b,c in re.findall(r'\$\[(\d+)(?:,\s*(\d+))?\]<=\(?(-?\d+)\)?',m['caps']):
            caps.append((int(a)-1,int(b)-1 if b else None,int(c)))
        return ('H',caps)
    s=go([]); 
    assert next(it,None) is None
    return s
def configs():
    t=open(os.environ['LEAN4CT']+'/FourColor/Configurations.lean').read()
    out=[]
    for m in re.finditer(r'def cf(\d+) : Config :=\s*⟨(true|false), \[([^\]]*)\], \[([^\]]*)\]⟩',t):
        assert int(m[1])==len(out)+1
        out.append((m[2]=='true',[int(x) for x in m[3].split(',')if x.strip()],[x.strip()[1:] for x in m[4].split(',')]))
    return out
if __name__=='__main__':
    def cnt(s): return 1+(cnt(s[5])+cnt(s[6]) if s[0]=='S' else 0)
    for n in range(5,12): print(n,cnt(script(n)))
    c=configs();print(len(c),c[0]); print(max(len(x[2]) for x in c), {y.split()[0] for x in c for y in x[2]})
