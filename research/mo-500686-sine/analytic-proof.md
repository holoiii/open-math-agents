# A sign change for the random odd sine series in MathOverflow 500686

For every assignment of signs to the odd primes, put
\[
a_\omega(n)=\prod_{p\parallel n}\omega(p),\qquad
f_\omega(x)=\sum_{n\ {\rm odd}}a_\omega(n)\,\frac{\sin(2\pi nx)}{n^2}.
\]
With positive probability there is an \(x\in(0,1/2)\) for which \(f_\omega(x)<0\). The following proof uses no numerical sign evaluations. It also applies when the coefficients are extended completely multiplicatively from the prime signs.

**From almost-sure to universal positivity.** At a fixed point each series is continuous in the prime signs with their product topology. Indeed its first \(N\) terms depend on finitely many signs and its remaining terms are bounded uniformly by \(\sum_{n>N}n^{-2}\). Consequently a single sign choice with a strict negative value at one point gives a cylinder of positive probability with that same strict inequality. Assume for contradiction that every choice is nonnegative throughout the given interval.

**Flipping a band of primes.** Write \(f\) for the baseline with every odd prime sign equal to \(-1\). For \(0<x<1/2\), flip all signs in the finite set
\[
P_x=\{p\text{ odd prime}: 2/3\le px\le5/6\}.
\]
For each \(p\in P_x\), the change in the term indexed by \(p\) is at most \(-\sqrt{3}/p^2\). Every other term that changes is indexed by an odd multiple \(pk\) for some \(p\in P_x\), with odd \(k\ge3\). The magnitude of its change is at most \(2/(pk)^2\). Summing this majorant may count some terms more than once, which only increases the upper bound. Since \(\sum_{k\ge3} k^{-2}\le\int_2^\infty t^{-2}dt=1/2\), nonnegativity of the modified series gives
\[
 f(x)\ \ge\ (\sqrt{3}-1)\sum_{p\in P_x}p^{-2}.
\]

**The prime bands force a divergent integral.** For \(0<\varepsilon<1/2\), integrate against \(x^{-2+\varepsilon}\,dx\) on \((0,1/2)\). Each interval \([2/(3p),5/(6p)]\) lies inside for every odd prime \(p\). Substitution \(u=px\) and nonnegative summation give
\[
 \int_0^{1/2}f(x)x^{-2+\varepsilon}dx
 \ge (\sqrt{3}-1)\!\int_{2/3}^{5/6}u^{-2+\varepsilon}du
            \sum_{p\ {\rm odd}}p^{-1-\varepsilon}
 \ge \frac{\sqrt{3}-1}{6}\sum_{p\ {\rm odd}}p^{-1-\varepsilon}.
\]
Euler's divergence of the sum of prime reciprocals makes this lower bound unbounded as \(\varepsilon\downarrow0\).

**The baseline gives a uniform upper bound.** The integral on \((0,\infty)\) is
\[
 (2\pi)^{1-\varepsilon}
 \left(\int_0^\infty \frac{\sin t}{t^{2-\varepsilon}}\,dt\right)
 F(1+\varepsilon),\qquad
 F(s)=\sum_{n\ {\rm odd}}\frac{a(n)}{n^s}.
\]
The interchange is absolutely justified for each \(\varepsilon>0\) in this range. After substituting \(t=2\pi n x\), the sum of absolute integrals is bounded by
\((2\pi)^{1-\varepsilon}(1/\varepsilon+2)\sum_{n\ge1}n^{-1-\varepsilon}\), using \(|\sin t|\le\min(t,1)\).

At each odd prime write \(q=p^{-s}\). The local factor for the baseline is
\[
 1-q+\frac{q^2}{1-q}=(1-q)\left(1+\frac{q^2}{(1-q)^2}\right).
\]
The product of the correction factors is bounded for every \(s>1\) by \(C=\exp((9/4)\sum_{n\ge3}n^{-2})\), since \(q\le1/3\). The product of \(1-q\) over odd primes is \(1/((1-2^{-s})\zeta(s))\le2/\zeta(s)\). Finally \(\zeta(1+\varepsilon)\ge \int_1^\infty t^{-1-\varepsilon}dt=1/\varepsilon\). Thus \(0<F(1+\varepsilon)\le2C\varepsilon\), which cancels the possible pole of the sine integral. The omitted interval \([1/2,\infty)\) has uniformly bounded absolute contribution, since \(|f|\le\zeta(2)\) and \(\int_{1/2}^\infty x^{-2+\varepsilon}dx\le4\). This contradicts the prime-band lower bound.

For the completely multiplicative convention the local factor is \((1+q)^{-1}=(1-q)/(1-q^2)\), whose correction product is likewise bounded uniformly by \(\zeta(2)\). The rest of the proof applies unchanged.

The argument also proves that the negative point can be chosen in any interval \((0,\eta)\), \(0<\eta<1/2\). One omits finitely many small primes in the lower bound and replaces the fixed cutoff \(1/2\) in the integrals by \(\eta\).

**Source and attribution.** The question and its connection with Conrey's Liouville-function sine series are due to the MathOverflow author. The proof above uses an all-negative baseline, a simultaneous perturbation of signs in a prime band, and an elementary Euler-product Mellin estimate. Developed for the conjecture by Codex for GitHub user holoiii on November 30, 2026. [Original question](https://mathoverflow.net/questions/500686)
