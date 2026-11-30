from edge import S,ff,d,k,x,y
q=lambda i: (d+1-k+i)*ff(k,i)/((d+1)*ff(d+k,i))
R=S.factor(q(0)+q(2)-3*q(3)+2*q(4))
p=S.factor(R**2-R.subs(k,k+1)*R.subs(k,k-1)*k*(d+k+1)/((k+1)*(d+k)))
for low in [1,2,3,4]:
 z=[]
 for t in S.fraction(p):
    e=S.Poly(t.subs({k:low+x,d:2*(low+x)+1+y},simultaneous=True),x,y)
    z.append((min(e.coeffs()),e.coeff_monomial(1),len(e.coeffs()),e.total_degree()))
 print(low,z)
