'''Direct exact consistency checks against near.py, without generating from the polynomial certificate.'''
from fractions import Fraction as Q
from math import comb,prod
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from near import near
from complete import pol,R

def fall(x,n):return prod(x-i for i in range(n))
def rise(x,n):return prod(x+i for i in range(n))
def run(max_a,max_b):
 cases=checks=0
 for a in range(2,max_a+1):
  for b in range(a,max_b+1):
   d=a+b+3;n=d+3;theta=d-1;S=near(n,a+3)
   def B(r):return comb(theta+r,r)
   for k in range(3,d-1):
    N=k-3;total=Q(0);q=Q(B(k+1)*B(k-1),B(k)**2)
    for i in range(N+1):
     j=N-i;A=a+1-i;BB=b+1-j
     weight=Q(comb(a+i,i)*comb(b+j,j),comb(theta+N-1,N))
     vs=[]
     for r in (k+1,k,k-1):
      def f(e,r):return Q((e+1-r)*comb(e+r,r),e+1) if 0<=r<=e else Q(0)
      v=(f(d,r-1)+f(d-1,r)+f(d-1,r-1)-2*f(d-1,r-2))/B(r)
      for l,sgn in [(1,-1),(2,1)]:
       t=r-l-N
       def h(u):return Q(comb(t,u)*rise(a+i+1,u)*rise(b+j+1,t-u),rise(theta+N,t))
       e=sum(h(u)*Q(max(A-u,0)*max(BB-t+u,0),(a+1)*(b+1)) for u in range(t+1))
       v+=sgn*Q(comb(theta+r-l-1,r-l),B(r))*e
      vs.append(v)
     v=2*vs[1]-vs[0]-q*vs[2];total+=weight*v
     num,den=pol(R(a),R(b),R(i),R(j),A-1,BB-1,True)
     assert v==Q(int(num.get((0,0,0,0),0)),int(den[(0,0,0,0)]))
     checks+=1
    assert total==2*Q(S[k],B(k))-Q(S[k+1],B(k+1))-q*Q(S[k-1],B(k-1)) and total>0
    cases+=1
 print('exact weighted shell gaps:',cases,'exact conditional allocations:',checks)
if __name__=='__main__':run(6,12)
