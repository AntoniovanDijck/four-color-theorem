#!/usr/bin/env python3
"""gen.py CRATE MODULE: drafts the lemmas that our spec functions agree with their twins."""
import re,sys,json
S='src/'; T='../twin/tree/src/FourColor/'
crate,mod=sys.argv[1:3]
RENAME={'Start':{'repeat':'repeat_from','leaf_table':'start_table','merge_table':'merge_row','prune1':'prune_one','prune2':'prune_two','prune3':'prune_three','colorings':'all_colorings'}}
OTHER={'cons':('tree_c','Ctree-cons'),'simple_leaf':('tree_c','Ctree-simple_leaf'),'merge_pair':('init_c','merge_pair'),'not_sparse':('con_c','not_sparse')}
SKIP={'size','kids_size','branches_size','Node','stack','stack_from','no_bits','rest','entries_size'}
exec(open('conf.py').read())
MODS=CRATES[crate]
def read(m,c=crate): return open(f'{S}{c}/specs/{m}.antt').read()
def where(m):
    for c,l in CRATES.items():
        if m in l: return c
text=read(mod)
# imports
FROM={}   # local name -> (module, name)
imports=[]
for m,names in re.findall(r'^from (\S+) use (.*)$',text,re.M):
    imports.append((m,names))
    for n in names.split(','):
        a=n.strip().split(' as '); FROM[a[-1].strip()]=(m,a[0].strip())
def blocks(t):
    out=[];cur=None
    for line in t.split('\n'):
        if not line.strip() or line.startswith('--') or line.startswith('from '): cur=None; continue
        if line[0]!=' ' : cur=[line]; out.append(cur)
        else: cur.append(line.strip())
    return [' '.join(b) for b in out]
def split_top(s,seps):
    out=[];d=0;cur='';i=0
    while i<len(s):
        ch=s[i]
        if ch in '([{⦃': d+=1
        if ch in ')]}⦄': d-=1
        hit=next((x for x in seps if d==0 and s.startswith(x,i)),None)
        if hit: out.append(cur);cur='';i+=len(hit);continue
        cur+=ch;i+=1
    out.append(cur); return [x.strip() for x in out]
def defs(m):
    b=blocks(read(m,where(m))); sig={};cl={};ab={}
    for x in b:
        k=re.match(r'(?:abbrev|unfoldable) pub (\S+)( \{\S+\})? : (.*)$',x)
        if k: sig[k[1]]=k[3]; cl[k[1]]=[]; continue
        n=x.split(' ')[0]
        if n in cl:
            p=split_top(x,[' = ']); l=p[0]; r=' = '.join(p[1:])
            cl[n].append((split_top(l,[' '])[1:],r))
    return sig,cl
sig,cl=defs(mod)
TYPES={}
def tymap(t):
    """the map from our type t, as a term, or None for the identity"""
    t=t.strip()
    while t.startswith('(') and t.endswith(')') and len(split_top(t[1:-1],['\0']))==1: t=t[1:-1].strip()
    p=split_top(t,[' × '])
    if len(p)>1:
        a=tymap(p[0]); b=tymap(' × '.join(p[1:]))
        if a is None and b is None: return None
        return f'(to_pair {a or "(λ x. x)"} {b or "(λ x. x)"})'
    h=split_top(t,[' '])
    if h[0]=='List': return f'(to_list {tymap(" ".join(h[1:])) or "(λ x. x)"})'
    if h[0]=='Option': return f'(to_option {tymap(" ".join(h[1:])) or "(λ x. x)"})'
    if t in('ℕ','Bool'): return None
    if t in BASE: return BASE[t]
    if t in ALIAS: return tymap(ALIAS[t])
    raise Exception('type '+t)
tw={}
for m in TWINS['rules']+['Trees'] if crate=='rules' else ['Trees']:
    for x in re.findall(r"^(?:abbrev )?pub (?:data |record )?(\S+)",open(T+'Twin/'+m+'.antt').read(),re.M): tw.setdefault(x,m)
TW2={}
def twin(n):
    if (mod,n) in TWN: return TWN[mod,n]
    if n in MK: return MK[n]
    if n in OTHER and where(mod)=='trees': return '.'.join(OTHER[n])
    n=RENAME.get(mod,{}).get(n,n)
    for c in (n,'FourColor-Twin-'+n):
        if c in tw: return f'w{tw[c]}.{c}'
    return None
out=[];made=[]
def expand(f):
    cs=cl[f]
    for i,al in EXPAND.get(f'{mod}.{f}',[])[::-1]:
        ps,r=cs[i]; new=[list(ps)]
        for pos,alts in al.items(): new=[q[:pos]+[a]+q[pos+1:] for q in new for a in alts]
        new=[(q,r) for q in new]
        cs=cs[:i]+new+cs[i+1:]
    return cs

used_mods=set()
def hard(r): return any(x in r for x in('cond ','&&','||',' - '))
def callees(r):
    res=[]
    for tok in re.findall(r"[^\s()\[\],]+",r):
        tok=re.sub(r'\.(\d|[a-z_0-9]+)$','',tok)
        if tok in sig and tok not in SKIP: l=f'{tok}-to'
        elif tok in FROM and FROM[tok][0].startswith('Rattle.') :
            m=FROM[tok][0].split('.')[-1]; n=FROM[tok][1]
            if n[0].isupper() or n in CONS: continue
            l=f'b{m}.{n}-to'; used_mods.add(m)
        elif tok in LIB:
            for l in LIB[tok]:
                if l not in res: res.append(l)
            continue
        else: continue
        if l not in res: res.append(l)
    return res
def strip(e):
    e=e.strip()
    while e.startswith('(') and e.endswith(')') and len(split_top(e[1:-1],[',']))==1 and matched(e): e=e[1:-1].strip()
    return e
def matched(e):
    d=0
    for i,c in enumerate(e):
        if c=='(': d+=1
        if c==')':
            d-=1
            if d==0: return i==len(e)-1
SIGS={}
def isf(t): return strip(t) in FT
def fbind(n,t):
    tw,al=FT[strip(t)]; xs=[f'y{i}' for i in range(len(al))]
    return f"({n} : {strip(t)}) (g_{n} : {tw}) (h_{n} : {' '.join(f'({x} : {a})' for x,a in zip(xs,al))} → {n} {' '.join(xs)} ≡ g_{n} {' '.join(mapped(x,a) for x,a in zip(xs,al))})"
def fun_arg(x):
    '''for a function as an argument: itself, its twin, and the proof that they agree'''
    x=strip(x); w=split_top(x,[' ']); 
    if w[0] in ENV and isf(ENV[w[0]]) : return x,'g_'+x,'h_'+x
    s_,M,n=sig_of(w[0]); ts=split_top(s_,[' → '])
    if M: used_mods.add(M)
    pre=(f'b{M}.' if M else '')+n+'-to'
    return qual(x),' '.join([twin_of(M,n)]+[mapped(y,tt) for y,tt in zip(w[1:],ts)]),' '.join([pre]+[par(qual(y)) for y in w[1:]])
ENV={}
def ty_of(e):
    e=strip(e)
    if e in ENV: return ENV[e]
    m=re.match(r'^(.*)\.([a-z_0-9]+)$',e)
    if m and ' ' not in e: return FIELDS[ty_of(m[1]),m[2]]
    if m and matched(m[1]): return FIELDS[ty_of(m[1]),m[2]]
    if len(split_top(e,[' ∷ ']))>1: return ty_of(split_top(e,[' ∷ '])[-1])
    h=split_top(e,[' '])[0]
    if h in('rotated',): return 'Part'
    return split_top(sig_of(h)[0],[' → '])[-1]
def bind(p,ty):
    p=strip(p)
    q=split_top(p,[' ∷ '])
    if len(q)>1: bind(q[0],' '.join(ty_parts(ty)[1][1:])); bind(' ∷ '.join(q[1:]),ty); return
    w=split_top(p,[' '])
    if len(w)==1: ENV[p]=ty; return
    if w[0]=='Some': bind(w[1],' '.join(ty_parts(ty)[1][1:])); return
    if w[0]=='suc': ENV[w[1]]='ℕ'; return
    if w[0] in CTORS:
        for x,t in zip(w[1:],CTORS[w[0]][0]): bind(x,t)
def sig_of(tok):
    if tok in sig: return sig[tok],None,tok
    if tok in FROM and FROM[tok][0].startswith('Rattle.'):
        M,n=FROM[tok]; M=M.split('.')[-1]
        if M not in SIGS: SIGS[M]=defs(M)[0]
        if n in SIGS[M]: return SIGS[M][n],M,n
    return None
def par(x): return x if re.match(r'^[^\s]+$',x) or (x[0]=='(' and matched(x)) else f'({x})'
def mapped(e,ty):
    m=tymap(ty); q=qual(e)
    return par(q) if m is None else f'({m[1:-1] if m[0]=="(" else m} {par(q)})'
import itertools
fresh_i=itertools.count()
def twin_of(M,n):
    global mod
    if M is None: return twin(n)
    old=mod; mod=M; r=twin(n); mod=old; return r
def ty_parts(ty):
    ty=strip(ty); ty=strip(ALIAS.get(ty,ty)); return split_top(ty,[' × ']),split_top(ty,[' '])
def at(p,v):
    m=re.match(r'^\(λ (i\d+)\. (.*)\)$',p,re.S)
    if m and matched(p): return re.sub(r'(?<!\w)'+m[1]+r'(?!\w)',v,m[2])
    return f'({p} {v})'
def pat(p,v): return par(at(p,v))
def path(e,ty):
    '''a path from the image of e to its twin, or None if they are the same'''
    e=strip(e); v=f'i{next(fresh_i)}'
    def app(ps,es,tys,head):
        return f'(λ {v}. {head} '+' '.join(par(fun_arg(x)[1]) if isf(t) else pat(p,v) if p else mapped(x,t) for p,x,t in zip(ps,es,tys))+')'
    tu=split_top(e[1:-1],[',']) if e.startswith('(') and matched(e) else []
    if len(tu)>1:
        tys=ty_parts(ty)[0]; tys=tys[:len(tu)-1]+[' × '.join(tys[len(tu)-1:])]
        ps=[path(x,t) for x,t in zip(tu,tys)]
        if not any(ps): return None
        xs=[at(p,v) if p else mapped(x,t) for p,x,t in zip(ps,tu,tys)]
        if len(xs)==3: return f'(λ {v}. ({xs[0]}, ({xs[1]}, {xs[2]})))'
        return f'(λ {v}. ({", ".join(xs)}))'
    for op,fn,k in (('||','prelude.Bool-or','Bool'),('&&','prelude.Bool-and','Bool')):
        q=split_top(e,[f' {op} '])
        if len(q)>2:
            assert op=='&&',e
            steps=[]; tail=q[-1]
            for k in range(len(q)-2,0,-1):
                a_=' && '.join(q[:k]); steps.append(f'and-assoc {par(qual(a_))} {par(qual(q[k]))} {par(qual(tail))}'); tail=f'({q[k]} && {tail})'
            return f"({' ∙ '.join(steps)} ∙ {path(q[0]+' && '+tail,ty)})"
        if len(q)>1:
            q=[q[0],f' {op} '.join(q[1:])]; ps=[path(x,'Bool') for x in q]
            a={'||':'or-is','&&':'and-is'}[op]+' '+par(qual(q[0]))+' '+par(qual(q[1])); return f"({a} ∙ {app(ps,q,['Bool']*2,fn)})" if any(ps) else f'({a})'
    q=split_top(e,[' ∷ '])
    if len(q)>1:
        q=[q[0],' ∷ '.join(q[1:])]; el=' '.join(ty_parts(ty)[1][1:])
        ps=[path(q[0],el),path(q[1],ty)]
        return app(ps,q,[el,ty],'prelude.List-cons-con') if any(ps) else None
    q=split_top(e,[' ++ '])
    if len(q)>1:
        q=[q[0],' ++ '.join(q[1:])]; ps=[path(x,ty) for x in q]
        el=tymap(' '.join(ty_parts(ty)[1][1:])) or '(λ x. x)'
        a=f'append-to {el} {par(qual(q[0]))} {par(qual(q[1]))}'
        return f'({a} ∙ {app(ps,q,[ty,ty],"prelude.List-append")})' if any(ps) else f'({a})'
    AR={' - ':('numbers.Nat-sub','sub-is'),' + ':('numbers.Nat-add','add-is'),' * ':('numbers.Nat-mul','mul-is'),' % ':('prelude.Nat-mod','mod-is')}
    for ops in ((' + ',' - '),(' * ',),(' % ',)):
        q=split_top(e,list(ops))
        if len(q)>1:
            b=q[-1]; k=len(e)-len(b)-3; a_,op=e[:k].strip(),e[k:k+3]; fn,ax=AR[op]; q=[a_,b]
            assert op in AR,(e,op)
            ps=[path(x,'ℕ') for x in q]
            a=f'sym ({ax} {par(qual(q[0]))} {par(qual(q[1]))})'
            return f'({a} ∙ {app(ps,q,["ℕ","ℕ"],fn)})' if any(ps) else f'({a})'
    if e.startswith('['):
        el=' '.join(ty_parts(ty)[1][1:]); x=e[1:-1].strip()
        if not x: return None
        xs=split_top(x,[',']); ps=[path(y,el) for y in xs]
        if not any(ps): return None
        r='prelude.List-nil-con'
        for y,p in list(zip(xs,ps))[::-1]: r=f'(prelude.List-cons-con {pat(p,v) if p else mapped(y,el)} {r})'
        return f'(λ {v}. {strip(r)})'
    w=[x for x in split_top(e,[' ']) if x]; h=w[0]
    pr=re.match(r'^(.*)\.(\d)$',e) if len(w)==1 else None
    if pr and pr[1] :
        x=strip(pr[1]); ww=split_top(x,[' '])[0]
        so=sig_of(ww)
        if not so: return None
        rt=split_top(so[0],[' → '])[-1]; p=path(x,rt)
        n=pr[2]
        if ty_parts(rt)[0].__len__()==3: n={'0':'0','1':'1.0','2':'1.1'}[n]
        return f'(λ {v}. {pat(p,v)}.{n})' if p else None
    fd=re.match(r'^(\(.*\))\.([a-z_]+)$',e)
    if fd and matched(fd[1]):
        p=path(fd[1],ty_of(fd[1])); return f'(λ {v}. {pat(p,v)}.{fd[2]})' if p else None
    if h=='cond':
        m=tymap(ty); f_=m or '(λ x. x)'
        ps=[path(w[1],'Bool'),path(w[2],ty),path(w[3],ty)]
        a=f'cond-out {f_} '+' '.join(par(qual(x)) for x in w[1:4]); b=app(ps,w[1:4],['Bool',ty,ty],'choose') if any(ps) else None
        return f'({a} ∙ {b})' if b else f'({a})'
    if h=='not':
        p=path(w[1],'Bool'); a=f'not-is {par(qual(w[1]))}'; return f'({a} ∙ (λ {v}. prelude.Bool-not {pat(p,v)}))' if p else f'({a})'
    if h in ('leb','ltb','eqb'):
        a,b=w[1:3]; ps=[path(a,'ℕ'),path(b,'ℕ')]; A,B=par(qual(a)),par(qual(b))
        base={'leb':f'sym (ble-is {A} {B})','ltb':f'sym (ble-is (suc {A}) {B})','eqb':f'sym (beq-is {A} {B})'}[h]
        fa=lambda p,x: pat(p,v) if p else par(qual(x))
        X,Y=fa(ps[0],a),fa(ps[1],b)
        g={'leb':f'numbers.Nat-ble {X} {Y}','ltb':f'numbers.Nat-ble (suc {X}) {Y}','eqb':f'numbers.Nat-beq {X} {Y}'}[h]
        return f'({base} ∙ (λ {v}. {g}))' if any(ps) else f'({base})'
    if h=='get_or' and w[3]=='End':
        used_mods.add('Quiz'); p=path(w[2],'ℕ'); a=f'bQuiz.entries_at-to {par(qual(w[1]))} {par(qual(w[2]))}'
        return f'({a} ∙ (λ {v}. wQuizzes.entries_at {mapped(w[1],"Table")} {pat(p,v)}))' if p else f'({a})'
    if h in POLY:
        lemma,fn,ks=POLY[h]
        if lemma.startswith('b'): used_mods.add(lemma[1:].split('.')[0])
        el=' '.join(ty_parts(ty)[1][1:]); f_=tymap(el) or '(λ x. x)'
        ts=[{'n':'ℕ','l':ty,'e':el}[k] for k in ks]; ps=[path(x,q) for x,q in zip(w[1:],ts)]
        a=f'{lemma} {f_} '+' '.join(par(qual(x)) for x in w[1:])
        return f'({a} ∙ {app(ps,w[1:],ts,fn)})' if any(ps) else f'({a})'
    if h=='length':
        lt=ty_of(w[1]); el=' '.join(ty_parts(lt)[1][1:]); p=path(w[1],lt); a=f'sym (length-to {tymap(el) or "(λ x. x)"} {par(qual(w[1]))})'
        return f'({a} ∙ (λ {v}. prelude.List-length {pat(p,v)}))' if p else f'({a})'
    if h in ('take','drop','replicate','reverse','get_or','set'):
        raise Exception('path: '+e)
    if h in ENV and isf(ENV[h]) and len(w)>1:
        ts=FT[strip(ENV[h])][1]; ps=[path(x,t) for x,t in zip(w[1:],ts)]
        a=f'h_{h} '+' '.join(par(qual(x)) for x in w[1:])
        return f'({a} ∙ {app(ps,w[1:],ts,"g_"+h)})' if any(ps) else f'({a})'
    so=sig_of(h)
    if so:
        s_,M,n=so; ts=split_top(s_,[' → '])[:-1]; a=w[1:]
        if len(a)>len(ts): ts=ts+FT[split_top(s_,[' → '])[-1]][1]
        assert len(a)==len(ts),(e,ts)
        if n in SKIP: raise Exception('path: '+e)
        ps=[None if isf(t) else path(x,t) for x,t in zip(a,ts)]
        if M: used_mods.add(M)
        tn=twin_of(M,n)
        base=' '.join([(f'b{M}.' if M else '')+n+'-to']+[' '.join(par(z) for z in fun_arg(x)) if isf(tt) else par(qual(x)) for x,tt in zip(a,ts)])
        return f'({base} ∙ {app(ps,a,ts,tn)})' if any(ps) else (f'({base})' if a else base)
    if h in CTORS:
        ts,fn=CTORS[h]
        if h=='Some': ts=[' '.join(ty_parts(ty)[1][1:])]
        ps=[path(x,t) for x,t in zip(w[1:],ts)]
        return app(ps,w[1:],ts,fn) if any(ps) else None
    if len(w)>1:
        if any(sig_of(re.sub(r'[()]','',x)) for x in re.findall(r"[^\s()]+",e)): raise Exception('path: '+e)
    return None
used_specs=set()
def qual(a):
    def g(m):
        x=m[0]; pre,x=re.match(r'(\.?)(.*)',x).groups()
        if pre: return m[0]
        if x in sig and not x[0].isupper(): return 'our.'+x
        if x in FROM and FROM[x][0].startswith('Rattle.'):
            M,n=FROM[x]; M=M.split('.')[-1]
            if n[0].isupper() or n in CONS: return x
            used_specs.add(M); return f'spec{M}.{n}'
        return x
    return re.sub(r"\.?[A-Za-z_«»][A-Za-z_0-9«»'-]*",g,a)
CONS=set(re.findall(r'^  (\S+) : ',"\n".join(read(m,c) for c,l in CRATES.items() for m in l),re.M))
over=OVER.get(mod,{})
for f in sig:
    if f in SKIP or f[0].isupper(): continue
    if f in over:
        if over[f]: out.append(over[f])
        continue
    ts=split_top(sig[f],[' → '])
    if ts[-1] in FT: ts=ts[:-1]+FT[ts[-1]][1]+['Bool']; sig[f]=' → '.join(ts); raw=f
    if twin(f) is None: out.append(f'-- no twin: {f}'); continue
    args=[]; k=0
    ar=ts[:-1]
    names=[f'x{i}' for i in range(len(ar))]
    try:
        ms=[None if isf(t) else tymap(t) for t in ts]
    except Exception as e:
        out.append(f'-- {f}: {e}'); continue
    def ap(m,x): return x if m is None else f'({m[1:-1] if m.startswith("(") else m} {x})'
    lhs=' '.join(['our.'+f]+names); 
    if names: lhs=f'({lhs})'
    lhs= lhs if ms[-1] is None else f'{ms[-1]} {lhs}'
    rhs=' '.join([twin(f)]+['g_'+x if isf(tt) else ap(m,x) for m,x,tt in zip(ms,names,ts)])
    binder=' '.join(f'({n} : {t})' if not isf(t) else fbind(n,t) for n,t in zip(names,ar))
    unf=f in re.findall(r'^unfoldable pub (\S+)',text,re.M)
    out.append(f'pub {f}-to : {binder+" → " if binder else ""}{lhs} ≡ {rhs}')
    if unf: out.append(f'unfolding our.{f}')
    for ci,(pats,r) in enumerate(expand(f)):
        pats=pats+names[len(pats):] ; j=[0]
        def fresh(p):
            def g(m): j[0]+=1; return f'u{j[0]}'
            return re.sub(r'(?<![\w])_(?![\w])',g,p)
        ps=[fresh(p) for p in pats]
        ps_=ps
        cs=[c for c in callees(r) if c!=f+'-to']
        # recursive calls with their arguments
        for m in re.finditer(r'(?<![\w.])'+re.escape(f)+r'(?![\w])',r):
            rest=r[m.end():]; d=0; e=0
            for e,ch in enumerate(rest+')'):
                if ch in '([': d+=1
                if ch in ')]':
                    d-=1
                    if d<0: break
                if ch==',' and d==0: break
            a=[x for x in split_top(rest[:e],[' ']) if x][:len(ar)]
            cs.append(' '.join([f+'-to']+[qual(x) for x in a]))
        cs=list(dict.fromkeys(cs)); rec=[c for c in cs if c.startswith(f+'-to') and ('our.' in c or 'spec' in c)]; cs=[c for c in cs if c not in rec]
        tac=TAC.get(f'{mod}.{f}.{ci}') or TAC.get(f'{mod}.{f}')
        body = 'refl' if not cs and not hard(r) else (f'simp ({", ".join(cs)})' if not hard(r) else f'grind ({", ".join(cs)})')
        body=body.replace(' ()','')
        ht=split_top(r,[' ']); hc=callees(ht[0]) if ht else []
        if rec and hc and len(hc)==1 and not any(x in ht for x in('++','&&','||','∷','+','-','::')) and hc[0]!=f+'-to':
            others=[c for c in cs if c!=hc[0]]
            ex=[]
            body=' '.join([hc[0]]+[qual(x) for x in ht[1:]])+f" ∙ rw ({', '.join(rec)})"+(f" ({'grind' if hard(r) else 'simp'} ({', '.join(others)}))" if others else '')
        elif rec: body=f"rw ({', '.join(rec)})"+(f' ({body})' if body!='refl' else '')
        if tac: body=tac.replace('CS',', '.join(cs)).replace('RS',', '.join(rec))
        ENV.clear()
        for x,tt in zip(ps,ar): bind(x,tt)
        if (crate=='rules' and f'{mod}.{f}' not in TACT) or f'{mod}.{f}' in PATH or f'{mod}.{f}.{ci}' in PATH: body='refl' if f in MK else REGROUP[f'{mod}.{f}.{ci}'][0]+' ∙ '+path(REGROUP[f'{mod}.{f}.{ci}'][1],ts[-1]) if f'{mod}.{f}.{ci}' in REGROUP else strip(path(r,ts[-1]) or 'refl')
        out.append(f'{" ".join([f+"-to"]+[f"{x} g_{x} h_{x}" if isf(tt) else x for x,tt in zip(ps,ar+["?"]*9)])} = {body}')
    out.append('')

body='\n'.join(out).replace('«with»-to','with-to')
words=set(re.findall(r'[^\s()\[\],{}⦃⦄]+',body)); words|={w.split('.')[0] for w in words}
def isused(n):
    n=n.strip().split(' as ')[-1].strip()
    if n.startswith('coded_'): return any(l+'-to' in body for l in ('append','drop','take','reverse','replicate','set','rotate'))
    if n=='[]': return '[' in body
    return n in words or (n.startswith('◌') and n.strip('◌') in words)
def fr(m,ns):
    ns=[n.strip() for n in ns if isused(n)]
    return [f'from {m} use {", ".join(dict.fromkeys(ns))}'] if ns else []
def names_of(f): return re.findall(r'^(?:instance )?(?:abbrev )?pub (?:data |record )?(\S+)',open(f'{S}bridge/specs/{f}.antt').read(),re.M)
head=[f'-- The functions of specs/{mod}.antt, as those of the translated proof.']
seen=False
for m,names in imports:
    ns=names.split(',')
    if m.startswith('Rattle.'): ns=[n for n in ns if n.strip().split(' as ')[0][0].isupper() or n.strip().split(' as ')[0] in CONS]
    if m.startswith('RattleGenerated'): ns=['◌≡◌','refl']+ns+['Bool','List','ℕ','Option','length','◌-◌']; seen=True
    head+=fr(m,ns)
if not seen: head+=['from RattleGenerated.Prelude use ◌≡◌, refl, Bool, List, ℕ']
head+=fr('std.Path',['ap','sym','◌∙◌'])
own=[x for x in re.findall(r'^  (\S+) : ',text,re.M)]+re.findall(r'pub (?:data|record) (\S+)',text)+[f for f in sig if f[0].isupper() and f!='Node']
head+=fr(f'Rattle.{crate}.specs.{mod}',own)
head+=fr('Rattle.bridge.specs.Base',names_of('Base'))+fr('Rattle.bridge.specs.Maps',names_of('Maps'))+(fr('Rattle.bridge.specs.RuleMaps',names_of('RuleMaps')) if crate=='rules' else [])
def us(m,a): return [f'use {m} as {a}'] if a in words else []
head+=us(f'Rattle.{crate}.specs.{mod}','our')
for m in sorted(used_specs|set(SPECS.get(mod,[]))): head+=us(f'Rattle.{where(m)}.specs.{m}','spec'+m)
for m in sorted(used_mods|set(EXTRA.get(mod,[]))): head+=us(f'Rattle.bridge.specs.{m}','b'+m)
for m in dict.fromkeys(TWINS['trees']+TWINS['rules']): head+=us(f'ml.FourColor.Twin.{m}','w'+m)
for m,a in (('ml.FourColor.Ctree','tree_c'),('ml.FourColor.InitCtree','init_c'),('ml.FourColor.CfContract','con_c'),('ml.Init.Prelude','prelude'),('ml.Init.Data.List.Basic','lists'),('ml.Base.Nat','numbers')): head+=us(m,a)
head+=HEAD.get(mod,[])
if mod=='Restrict': head.append('from Rattle.trees.specs.Gram use leaf0, leaf1, leaf2, leaf3, leaf01, leaf12, leaf13, leaf23')
open(f'{S}bridge/specs/{mod}.antt','w').write('\n'.join(head+['',body])+'\n')
