"""Exact logarithmic-concavity certificates for fixed near-fan flip indices."""
from functools import cache
from math import comb
from pathlib import Path
import json
import sys
import sympy as S
from sympy.functions.combinatorial.factorials import FallingFactorial as ff
d,k,x,y=S.symbols('d k x y')

def terms(j):
    a=[(0,1,1),(1,0,1),(1,1,1),(1,2,-2)]
    q=max(j-3,0)
    for i in range(q+1):
        z=comb(q+i,i)*(q+1-i)//(q+1)
        a.extend([(j,1+i,-z),(j,2+i,z)])
    return a
@cache
def ratio(j,c):
    # c=d-k (None means away from the upper truncation).
    active=[(h,i,v) for h,i,v in terms(j) if c is None or c+i>=h]
    return S.factor(sum(v*(d-h+1-k+i)*ff(d,h)*ff(k,i)/((d-h+1)*ff(d+k,h+i)) for h,i,v in active))

def verify(j):
    # Assume d>=2*j+4 to exclude singular hypergeometric denominators,
    # smaller cases verified directly. Better lower bounds below.
    C=2*j+4
    large=ratio(j,None)
    # Interior k>=1, d-k>=C. Numerator/denominator exact expanded coefficients.
    def evalgap(p,q,r):
        return S.factor(p*p-q*r*k*(d+k+1)/((d+k)*(k+1)))
    p=evalgap(large,large.subs(k,k-1),large.subs(k,k+1))
    gr=[]
    def cert(f,sub,gens):
        u,v=S.fraction(f);checks=[]; proof=[]
        for poly in (u,v):
            if len(gens)==2:
                # Faster coefficient extraction via substitution into additive factors.
                P=S.Poly(poly.subs(sub, simultaneous=True),*gens)
            else: P=S.Poly(poly.subs(sub),*gens)
            z=P.coeffs()
            assert P.coeff_monomial(1)>0, (j, gens, P.coeff_monomial(1))
            checks.append((min(z),len(z),P.total_degree()))
        assert all(q[0]>0 for q in checks),checks
        return checks
    gr.append(('interior',cert(p,{k:x+1,d:x+1+y+C},(x,y))))
    for c in range(-0,C):
        # Here k=d-c, so compute all three by substituting d-k=c first.
        at=lambda cc: S.factor(ratio(j,cc).subs(k,d-cc))
        p=evalgap(at(c),at(c+1),at(c-1)).subs(k,d-c).factor()
        gr.append((c,cert(p,{d:x+2*j+4},(x,))))
    return gr
if __name__=='__main__':
 sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
 from near import near
 for j in map(int,sys.argv[1:]):
    rows=verify(j)
    checks=0
    for n in range(max(4,j+2),2*j+7):
        a=near(n,j)
        for k1 in range(1,len(a)-1):
            assert a[k1]**2>=a[k1-1]*a[k1+1], (n,j,k1,a)
            checks+=1
    print(json.dumps(dict(j=j,finite_inequalities=checks,certificate=rows),default=int), flush=True)
