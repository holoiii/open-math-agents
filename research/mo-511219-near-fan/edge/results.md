# Near-fan log-concavity certificates

Let $d=n-3$. Write $B_d(k)=(d+1-k){d+k\choose k}/(d+1)$ for $0\le k\le d$, and zero otherwise. The shell polynomial of the fan is $F_d(t)=\sum_k B_d(k)t^k$. For a near-fan with the flipped diagonal indexed by $j$, the following results use the coefficient formula derived in ../near.py. Proving that formula represents the graph shells is a separate combinatorial step.

## All distances at flip indices 2, 3, and 4

For $j=2,3,4$ and $n\ge j+2$, the coefficients given by the near-fan formula satisfy every log-concavity inequality. Reflection of the polygon gives the same result at index $n-j$.

Normalize the $k$-th coefficient by ${d+k\choose k}$, and denote the resulting ratio by $R(d,k)$. Each shifted term $B_{d-h}(k-i)$ has normalized value
$$
\frac{d-h+1-k+i}{d-h+1}
\frac{d^{\underline{h}}k^{\underline{i}}}{(d+k)^{\underline{h+i}}},
$$
provided $k-i\le d-h$. Terms exceeding this upper bound must be zeroed. Negative lower indices are handled by the vanishing $k^{\underline{i}}$. Small $d$ with vanishing denominators are checked directly.

If $a=\max(0,j-3)$, the signed triples $(h,i,c)$ forming $R$ are
$$
(0,1,1),(1,0,1),(1,1,1),(1,2,-2),
\quad
(j,1+t,-B_a(t)),\quad(j,2+t,B_a(t)),\quad 0\le t\le a.
$$
With the binomial factors removed, the gap is
$$
R(d,k)^2-\frac{k(d+k+1)}{(k+1)(d+k)}R(d,k-1)R(d,k+1).
$$
For each of the three $j$, set $C=2j+4$. If $d\ge C$ and $d-k\ge C$, set $k=1+x, d=k+C+y$. If $d\ge C$ and $0\le d-k=c<C$, fix $k=d-c$ and set $d=C+x$. The certificate script cancels the rational expression in each case and checks that numerator and denominator both have a strictly positive constant and no negative coefficient. This proves positivity for all nonnegative $x,y$, including arbitrarily large polygons. For $d<C$ it checks each $k$ directly. Run `python edge.py 2 3 4`; verified.jsonl records the resulting coefficient counts, minima, and degrees.

## A triangular region valid for arbitrary flip index

Assume $3\le j\le n/2$. The untruncated generating series of the Catalan row is $f_d(t)=(1-2t)/(1-t)^{d+2}$. It agrees with $F_d$ through degree $d+1$, since the coefficient at $d+1$ vanishes. Up to degree $j-1$, the two smaller Catalan factors are unaffected by truncation. In this range the entire near-fan shell series is therefore
$$
f_d(t)(1+t^2-3t^3+2t^4).
$$
For $2\le k\le j-2$, this applies to all three consecutive coefficients. The resulting normalized gap with $k=2+x, d=2k+1+y$ has a numerator with 66 positive coefficients and a denominator with 77. Their constants are 6,480,000 and 38,102,400, respectively, and the smallest nonzero coefficient of each is 1. The substitution covers the region since $d=n-3\ge2j-3\ge 2k+1$. At $k=1$ the gap is $d(d-1)/2$. Run `python triangular.py` to reproduce the symbolic expansions.

## Last log-concavity comparison

For $3\le j\le n-3$, put $a=j-3,b=n-j-3$, so $a+b=d-3$. With $C_i$ the Catalan numbers, the three relevant coefficients are
$$
s_{d+1}=C_d-2C_{d-1},\quad s_d=C_d-C_{d-1},\quad
s_{d-1}=C_d-C_{d-1}+2C_{d-2}+C_a C_b.
$$
Concatenating two Dyck paths gives $C_a C_b\le C_{d-3}$. Consequently the last gap, divided by $C_d^2$, is at least
$$
\frac{3(d+1)(5u^3+18u^2+21u+6)}{8(2d-5)(2d-3)(2d-1)^2},\qquad u=d-3\ge0.
$$
It is strictly positive.

The preceding gap, at $k=d-1$, also has an elementary proof. Write $E=C_d-C_{d-1}$, $A=E+2C_{d-2}$, $B=E-C_{d-1}+3C_{d-2}$, and $Z=C_aC_b$. Then $s_d=E$, $s_{d-1}=A+Z$, and $s_{d-2}=B+([a>0]+[b>0]-1)Z\le B+Z$. The two highest entries of a Catalan-triangle row coincide unless the row has length one; that accounts for the indicator terms. Now
$$
A^2-EB=E(C_{d-1}+C_{d-2})+4C_{d-2}^2>0.
$$
As $2A-E>0$, the full gap is at least $A^2-EB+(2A-E)Z+Z^2>0$.
