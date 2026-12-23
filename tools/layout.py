"""Draws each configuration as a planar map in the unit disc, and colors it: layout.py OUT"""
import sys,json
import numpy as np
from parse import configs
def build(program):
    """The map that a program builds: edges, the vertex of each open end, inner faces and the open faces between ends."""
    edges=[];n=1;ends=[0,0,0];gaps=[[0],[0],[0]]   # gaps[i] lies between ends i and i+1
    faces=[];started=False
    for step in reversed(program):
        if step[0]=='R':
            if started:
                k=int(step.split()[1])%len(ends); ends=ends[k:]+ends[:k]; gaps=gaps[k:]+gaps[:k]
        elif step=='Y':
            if not started: started=True; continue
            w=n;n+=1;edges.append((ends[0],w))
            gaps[-1]=gaps[-1]+[w]; gaps[0]=[w]+gaps[0]
            ends=[w,w]+ends[1:]; gaps=[[w]]+gaps
        else:
            a,b=n,n+1;n+=2;edges+=[(ends[0],a),(ends[1],b),(a,b)]
            faces.append(gaps[0]+[b,a]); gaps[-1]=gaps[-1]+[a]; gaps[1]=[b]+gaps[1]
            gaps[0]=[a,b]; ends=[a,b]+ends[2:]
    return n,edges,ends,faces,gaps
def place(n,edges,ends):
    r=len(ends);t=2*np.pi*np.arange(r)/r+np.pi/2; rim=np.stack([np.cos(t),np.sin(t)],1)
    es=np.array(edges);w=np.ones(len(es));v=np.ones(r)
    for _ in range(60):
        L=np.zeros((n,n));B=np.zeros((n,2))
        for (a,b),x in zip(edges,w): L[a,a]+=x;L[b,b]+=x;L[a,b]-=x;L[b,a]-=x
        for i,a in enumerate(ends): L[a,a]+=v[i];B[a]+=v[i]*rim[i]
        p=np.linalg.solve(L,B)
        d=np.linalg.norm(p[es[:,0]]-p[es[:,1]],axis=1);e=np.linalg.norm(p[ends]-rim,axis=1)
        m=np.mean(d); w*=(d/m)**.35; v*=(e/m/.8)**.35
    return p,rim
def color(faces,k):
    """4 colors for faces, given as sets of vertices, so that those that share an edge differ. `k` picks the names."""
    near=[[j for j in range(len(faces)) if j!=i and len(faces[i]&faces[j])>=2] for i in range(len(faces))]
    c=[None]*len(faces)
    def go():
        left=[i for i in range(len(faces)) if c[i] is None]
        if not left: return True
        i=max(left,key=lambda i:(len({c[j] for j in near[i]}-{None}),len(near[i])))
        for q in range(4):
            q=(q+k+i)%4
            if all(c[j]!=q for j in near[i]):
                c[i]=q
                if go(): return True
        c[i]=None; return False
    assert go(); return c
def area(q): x,y=q[:,0],q[:,1]; return (x*np.roll(y,-1)-y*np.roll(x,-1)).sum()/2
out=[];worst=9;sizes={}
for k,(sym,contract,program) in enumerate(configs()):
    n,edges,ends,faces,gaps=build(program); r=len(ends)
    assert all(len(f)>=5 for f in faces),(k,[len(f) for f in faces])
    p,rim=place(n,edges,ends); allp=np.concatenate([p,rim])
    polys=faces+[g+[n+(i+1)%r,n+i] for i,g in enumerate(gaps)]
    a=[abs(area(allp[f])) for f in faces]; s={np.sign(area(allp[f])) for f in polys}
    assert len(s)==1,(k,s); worst=min(worst,min(a)); sizes[r]=sizes.get(r,0)+1
    # A rim edge isn't an edge of the map; ring faces next to each other share an end.
    c=color([set(f) for f in faces]+[set(g)|{n+i,n+(i+1)%r} for i,g in enumerate(gaps)],k)
    out.append({'n':n,'r':r,'p':[int(round(z*999)) for q in p for z in q],'f':faces,'g':gaps,'c':c})
json.dump(out,open(sys.argv[1],'w'),separators=(',',':'))
print(len(out),'smallest face',worst,sizes,'faces',max(len(o['f']) for o in out))
