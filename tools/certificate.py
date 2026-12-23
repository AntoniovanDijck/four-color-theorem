"""Writes the certificate: 2 bytes for the number of configurations, those, and a script for each arity from 5 to 11."""
import sys
from parse import script,configs
def config(c):
    st=[]
    for x in c[2]: st.append(200 if x=='H' else 201 if x=='Y' else int(x.split()[1]))
    return [int(c[0]),len(c[1])]+c[1]+[len(st)]+st
def enc(s):
    if s[0]=='S': return [s[1],s[2],s[3],int(s[4])]+enc(s[5])+enc(s[6])
    if s[0]=='M': return [5,s[1]//256,s[1]%256,s[2],int(s[3])]
    if s[0]=='R': return [6]
    return [7,len(s[1])]+[x for i,j,b in s[1] for x in (i,255 if j is None else j,max(b,0),max(-b,0))]
sys.setrecursionlimit(10**6)
def build(cs,scripts):
    return bytes([len(cs)//256,len(cs)%256]+[x for c in cs for x in config(c)]+[x for s in scripts for x in enc(s)])
if __name__=='__main__':
    out=build(configs(),[script(n) for n in range(5,12)])
    open(sys.argv[1],'wb').write(out); print(len(out))
