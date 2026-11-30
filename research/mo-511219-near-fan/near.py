from math import comb
from functools import cache
from itertools import combinations
@cache
def fan(n):
 if n<3:return [1]
 d=n-3
 return [(d+1-k)*comb(d+k,k)//(d+1) for k in range(d+1)]
def near(n,j):
 base=fan(n); prev=fan(n-1); a=fan(j);b=fan(n-j)
 out=[0]*(len(base)+1)
 for k,x in enumerate(base):out[k+1]+=x
 for k,x in enumerate(prev):out[k]+=x;out[k+1]+=x;out[k+2]-=2*x
 for i,x in enumerate(a):
  for j,y in enumerate(b):out[i+j+1]-=x*y;out[i+j+2]+=x*y
 return out
@cache
def tri(a,b):
 if b-a<=1:return [frozenset()]
 return [u|v|frozenset(e for e in [(a,k),(k,b)] if e[1]-e[0]>1) for k in range(a+1,b) for u in tri(a,k) for v in tri(k,b)]
def validate(n):
 from collections import defaultdict,deque,Counter
 ts=tri(0,n-1); edges=defaultdict(list)
 for u in ts:
  for e in u:edges[u-{e}].append(u)
 for j in range(2,n-1):
  t=frozenset([(0,k) for k in range(2,n-1) if k!=j]+[(j-1,j+1)])
  ds={t:0};q=deque([t])
  while q:
   u=q.popleft()
   for e in u:
    for v in edges[u-{e}]:
     if v not in ds:ds[v]=ds[u]+1;q.append(v)
  counts=Counter(ds.values());f=near(n,j)
  assert [counts[k] for k in range(len(f))]==f,(n,j,counts,f)
if __name__=='__main__':
 for n in range(4,12):validate(n)
 print('BFS agreement at all tested centers through n=11',flush=True)
 for n in range(4,161):
  for j in range(2,n//2+1):
   s=near(n,j)
   for k in range(1,len(s)-1):
    if s[k]**2<s[k-1]*s[k+1]:print('COUNTEREXAMPLE',n,j,k,flush=True);exit()
 print('No near-fan counterexample through n=160')
