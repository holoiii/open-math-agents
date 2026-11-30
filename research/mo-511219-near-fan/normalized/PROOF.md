# Log-concavity of the near-fan shell polynomial

Let $F_e(z)$ have coefficient $F_e(r)=\binom{e+r}{r}(e+1-r)/(e+1)$ at $0\le r\le e$, and zero elsewhere. Let $n=d+3$, $2\le j\le n-2$, $a=j-3$, $b=n-j-3$. Put $F_{-1}=1$. The result concerns the coefficients $s_k$ of the explicit polynomial
\[
S(z)=zF_d(z)+(1+z-2z^2)F_{d-1}(z)+(z^2-z)F_a(z)F_b(z).
\]
They satisfy $s_k^2\ge s_{k-1}s_{k+1}$ for every $1\le k\le d$. The geometric identification of $S$ with the distance enumerator of a near-fan triangulation is a separate theorem.

The exact symbolic proofs in `../edge/results.md` cover all $k$ if either $a<2$ or $b<2$, using the symmetry in $a,b$. They also cover $k=1,2,d-1,d$ for the remaining parameters. It is enough to assume $a,b\ge2$ and $3\le k\le d-2$ below.

## A linear sufficient inequality

Put $\theta=a+b+2=d-1$, $B(r)=\binom{\theta+r}{r}$, $h_r=s_r/B(r)$, and
\[
q=\frac{B(k+1)B(k-1)}{B(k)^2}=\frac{k(d+k)}{(k+1)(d+k-1)}\in(0,1).
\]
We prove $2h_k>h_{k+1}+q h_{k-1}$. This implies strict ordinary log-concavity by arithmetic–geometric mean. Positivity may either be taken from the shell interpretation or derived intrinsically. Indeed $s_2>0$ by the small-shell formula and $s_{d-1}>0$ by the Catalan expression. A nonpositive minimum in $[2,d-1]$ is impossible because $2h_k>h_{k+1}+q h_{k-1}\ge(1+q)h_k$ there. Thus $h_k>0$ throughout the relevant interval.

Let $A(d,r)$ be the part of $h_r$ obtained from the first two summands of $S$. Using adjacent binomial-coefficient identities gives
\[
 A(d,r)=\frac{d-r}{d}+\frac{r(d+2-r)}{d(d+1)}+\frac{r(d+1-r)}{d(d+r-1)}-\frac{2r(r-1)(d+2-r)}{d(d+r-1)(d+r-2)}.
\]
All indices $r=k-1,k,k+1$ here are at most $d-1$.

## Transporting three coefficients to a common probability distribution

Set $C_s=[z^s] F_aF_b$ and use a two-color Pólya urn beginning with $a+1,b+1$ balls. Draw a ball uniformly, return it, and add one ball of its color. For $s$ draws, the probability of counts $(u,v)$ with $u+v=s$ is
\[
 p_s(u,v)=\frac{\binom{a+u}{u}\binom{b+v}{v}}{\binom{\theta+s-1}s}.
\]
This follows by multiplying the probabilities for any fixed order of colors and summing over the orders. In particular, $C_s/\binom{\theta+s-1}s$ is the mean of $(a+1-u)_+(b+1-v)_+/((a+1)(b+1))$ under $p_s$. The positive part implements exactly both ballot truncations.

Condition on the counts $(i,j')$ after $n_0=k-3$ draws. Write $U=a+1-i$, $V=b+1-j'$ and $n_0=i+j'$. For $r=k+1-m$ with $m=0,1,2$ and $l=1,2$, drawing $t=4-m-l$ more balls gives $r-l$ total draws. The following quantity has expectation $C_{r-l}/B(r)$:
\[
 P_{m,l}=\frac{\theta\,r^{\underline l}}{(\theta+r)^{\underline{l+1}}(a+1)(b+1)} \sum_{u=0}^t\binom{t}{u}
 \frac{(a+i+1)^{\overline{u}}(b+j'+1)^{\overline{t-u}}}{(\theta+n_0)^{\overline t}}
 (U-u)_+(V-t+u)_+.
\]
Here underlining and overlining denote falling and rising factorials. The prefactor uses the ratio of the two displayed binomial coefficients at indices $r-l$ and $r$. Define
\[
 v_m=A(d,k+1-m)+P_{m,2}-P_{m,1},\qquad G=2v_1-v_0-qv_2.
\]
The target linear gap is exactly $\sum_{i+j'=n_0} p_{n_0}(i,j') G(i,j')$.

## Complete positivity certificate

There are ten polynomial checks over the nonnegative integers. `complete.py` produces their complete numerators in the exact integer polynomial ring and checks that every nonzero coefficient and the constant term are strictly positive. Each common denominator is a product of $d,d+1,a+1,b+1,k+1,k$ and positive factors $d+k-h$ with $0\le h\le4$. For a fixed $(a,b,k)$ this common denominator is identical at every urn state, since the program includes the denominators of zero summands as well. Its factors are strictly positive throughout the specified domain.

1. If $U\le0$ or $V\le0$, every $P_{m,l}$ vanishes. The remaining expression depends only on $k,d$. The substitution $k=x+3,d=k+2+y$ exhausts this case, and its numerator has 44 positive coefficients. The code picks an auxiliary $a,b$ realizing those $k,d$, which only changes the positive factor used to clear the denominator.
2. If $U,V\ge2$, exchange colors so that $U\le V$. There are six cases given by their membership in $\{2,3,[4,\infty)\}$; $t\le3$ makes this distinction sufficient. Parametrize $i=x+\max(3-U,0)$ and $a=i+U-1$ to impose $a\ge2$, and analogously on the other side. An unbounded slack class is $4+z$ or $4+w$. The resulting numerators have respectively 45, 44, 200, 43, 198 and 683 positive coefficients.
3. If $U=1$, then $i=a\ge2$ and $V\ge3$, because $U+V=d-k+2\ge4$. Pair this urn state with its neighbor $(i-1,j'+1)$, which has slacks $(2,V-1)$. The ratio of the neighbor's probability to the original probability simplifies to $(b+j'+1)/(2(j'+1))$. When $V\ge4$, the combination $2(j'+1)G(i,j')+(b+j'+1)G(i-1,j'+1)$ has a strictly positive numerator. The two certificates ($V=4$, $V\ge5$) have 53 and 262 positive coefficients. If the opposite endpoint $V=1$ also occurs, its paired neighbor is distinct, since $U+V\ge5$. Colors may be exchanged without changing $G$ or weights.
4. When $(U,V)=(1,3)$, both exceptional endpoints share the same center $(2,2)$. The actual pairs $(i,j')$ are $(a,b-2),(a-1,b-1),(a-2,b)$. Relative to the center, the respective endpoint weights are $(2b-2)/(2b-1)$ and $(2a-2)/(2a-1)$. The weighted sum of all three, after clearing the positive denominators, has 64 positive coefficients, smallest 16.

These cases partition every allocated probability mass, counting each inward neighbor only once. For every $a,b\ge2$ and $3\le k\le d-2$ a nonempty family of urn states exists. Its positive total gives the claim. The end comparisons and the small-$a$ or small-$b$ cases are supplied by `../edge/results.md`.

## Reproduction

From this directory, `python complete.py` validates all ten universal polynomials using SymPy over the exact integers; `complete.log` records their coefficient counts, minima, and constant terms. `python independent.py` reconstructs each urn expectation with standalone fraction arithmetic and independently compares the result with the original ballot-polynomial coefficients and with the certificate's local rational function. The finite checks in the latter program are supplementary.
