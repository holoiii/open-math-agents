"""Integer coefficient positivity certificate for all near-fan shells, 3 ≤ k ≤ d−2 and a,b ≥ 2.
See PROOF.md for the probabilistic identities and the division into cases.
Run python complete.py. Requires SymPy (exact integer polynomial rings)."""
from collections import Counter
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring
R,x,y,z,w = ring('x,y,z,w',ZZ)

def pol(a,b,i,j,uMax,vMax,return_fraction=False):
 n=i+j;N=n+4;d=a+b+3;M=d+N-1;theta=d-1
 factors={'d':d,'dp':d+1,'ap':a+1,'bp':b+1, 'N':N,'N1':N-1, **{q:M-q for q in range(6)}}
 terms=[]
 def term(c,num,den,pos=[]):
  den=Counter(den);pos=Counter(pos);it=den&pos;den-=it;pos-=it
  terms.append((c,num,den,pos))
 def fall(v,k):
  h=R.one
  for g in range(k):h*=v-g
  return h
 for m,c in [(0,-1),(1,2),(2,-1)]:
  k=N-m
  pre=['N',1] if m==2 else [];pp=['N1',0] if m==2 else []
  term(c,d-k,['d']+pre,pp)
  term(c,k*(d+2-k),['d','dp']+pre,pp)
  term(c,k*(d+1-k),['d',m]+pre,pp)
  term(-2*c,k*(k-1)*(d+2-k),['d',m,m+1]+pre,pp)
  for l,coef in [(1,-1),(2,1)]:
   t=4-m-l
   H=sum((comb(t,u)*fall(a+i+u,u)*fall(b+j+t-u,t-u)*(a+1-i-u)*(b+1-j-t+u) for u in range(max(t-vMax,0),min(t,uMax)+1)),R.zero)
   term(c*coef,theta*fall(k,l)*H,['ap','bp']+list(range(m,m+l+1))+list(range(5-t,5))+pre,pp)
 common=Counter()
 for c,num,den,pos in terms:common |= den
 total=R.zero
 for c,num,den,pos in terms:
  val=c*num
  for q,n in ((common-den)+pos).items():val*=factors[q]**n
  total+=val
 if return_fraction:
  den=R.one
  for v,power in common.items(): den*=factors[v]**power
  return total,den
 return total


def certificate():
 # A=a+1-i and B=b+1-j; only values up to 4 enter the individual numerators.
 for A in (2,3,4):
  for B in range(A,5):
   i=x+max(3-A,0); j=y+max(3-B,0)
   a=i+A-1+(z if A==4 else 0); b=j+B-1+(w if B==4 else 0)
   yield f"interior A={A}, B={B} (4 denotes ≥4)",pol(a,b,i,j,A-1,B-1)
 # No convolution when A<=0 or B<=0. The rational expression then depends
 # only on k,d. Take a,b arbitrarily to realize those values. The common
 # denominator used by pol remains positive.
 yield "empty support", pol(x+y+2,0,x,0,-1,0)
 # When A=1 and B>=4 the neighbor (A=2,B-1) is available exclusively here.
 # Its mass is (b+j+1)/(2*(j+1)) times the exceptional endpoint mass.
 for B in (4,5):
  i=x+2; j=y; a=i; b=j+B-1+(w if B==5 else 0)
  yield f"adjacent pair A=1,B={B} (5 denotes ≥5)", (
    2*(j+1)*pol(a,b,i,j,0,B-1) + (b+j+1)*pol(a,b,i-1,j+1,1,B-2))
 # For A+B=4, both exceptional terms use the same neighbor (2,2).
 a=x+2;b=y+2
 yield "three adjacent terms", (
    (2*a-1)*(2*b-1)*pol(a,b,a-1,b-1,1,1)
    +(2*b-2)*(2*a-1)*pol(a,b,a,b-2,0,2)
    +(2*a-2)*(2*b-1)*pol(a,b,a-2,b,2,0))

if __name__=='__main__':
 for what,p in certificate():
  assert p and min(p.values())>0 and p[(0,0,0,0)]>0
  print(what, len(p), min(p.values()), p[(0,0,0,0)], sep=' | ')
