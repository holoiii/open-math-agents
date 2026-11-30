"""Reconstruct and replay the periodic seam for arbitrary multiplicities."""
from pathlib import Path
import sys
def lifted(n,T,seam,p,r,file):
 M=[[0]*n for _ in range(T)]
 for line in Path(file).read_text().splitlines():
  t,a,b=map(int,line.split())
  d=(b-a+n//2)%n-n//2
  assert M[t][a]==M[t][b]==0
  M[t][a]=d;M[t][b]=-d
 return [s[:seam]+s[seam:seam+p]*r+s[seam:] for s in M]
def check(n,c,delta,M):
 t=(n//2-c)*n+delta
 o=list(range(n));seen=[{i} for i in o]
 def s(a,b):
  x,y=o[a],o[b]
  assert b not in seen[x] and a not in seen[y],(a,b,x,y)
  o[a],o[b]=y,x;seen[x].add(b);seen[y].add(a)
 for k in range(t):s(2*k%n,(2*k+1)%n)
 for row in M:
  for a,d in enumerate(row):
   if d:
    b=(a+d)%n
    assert row[b]==-d,(a,b,d,row[b])
    if a<b:s(a,b)
 assert all(len(q)==n for q in seen)
if __name__=='__main__':
 n,c,T,delta,_,seam,p,width=map(int,sys.argv[1].split('rounds-')[1].split('.txt')[0].split('-'))
 for r in range(int(sys.argv[2])+1):
  M=lifted(n,T,seam,p,r,sys.argv[1]);nn=n+r*p
  check(nn,c,delta,M)
  print(nn,flush=True)
