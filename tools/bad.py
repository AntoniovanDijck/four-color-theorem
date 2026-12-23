"""Writes certificates that differ in one place each: bad.py FOLDER

All are wrong but `still-right`: configuration 1 is reducible with any contract.
"""
import sys,os
from certificate import build,configs,script
d=sys.argv[1]; os.makedirs(d,exist_ok=True)
cs=[(c[0],list(c[1]),list(c[2])) for c in configs()]; ss=[script(n) for n in range(5,12)]
def cap(s):
    """Lowers the first positive bound of a cap."""
    if s[0]=='S':
        for i in (5,6):
            r=cap(s[i])
            if r: return (*s[:i],r,*s[i+1:])
        return None
    if s[0]=='C' or s[0] not in 'SMR':
        for k,(i,j,b) in enumerate(s[1]):
            if b>0: return (s[0],[*s[1][:k],(i,j,b-1),*s[1][k+1:]])
    return None
def save(n,b): open(d+'/'+n,'wb').write(b)
good=build(cs,ss)
save('truncated',good[:-1])
save('no-configs',build([],ss))
save('without-first-config',build(cs[1:],ss))
save('six-scripts-swapped',build(cs,[ss[1],ss[0],*ss[2:]]))
for n in (7,8):
    r=cap(ss[n-5]); assert r; save('lower-bound-%d'%n,build(cs,[*ss[:n-5],r,*ss[n-4:]]))
save('last-config-contracts-nothing',build([*cs[:-1],(cs[-1][0],[],cs[-1][2])],ss))
i=next(i for i,c in enumerate(cs) if c[1]); c=cs[i]
save('still-right',build([*cs[:i],(c[0],[(e+1)%5 for e in c[1]],c[2]),*cs[i+1:]],ss))
print(sorted(os.listdir(d)))
