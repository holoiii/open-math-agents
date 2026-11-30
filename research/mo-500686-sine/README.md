# A counterexample to MathOverflow 500686

Let the signs at the odd primes be independent fair coins. For odd n write X(n) for the product of the signs at primes occurring with exponent exactly one in n. At x = 1/200000 there is a finite event of positive probability on which

    sum over positive odd n of X(n) sin(2π n x) / n²
      ≤ −199928303 / 3000000000000000 < 0.

This answers the almost-sure nonnegativity question posed on MathOverflow. The event fixes all 412848 odd prime signs through 6000000. For each such prime p choose −1 if p mod 200000 is smaller than 100000, and +1 otherwise. The event has probability 2^(−412848) by independence. All subsequent signs can vary freely. The source specifies p ∥ n and the merged Lean statement filters for valuation exactly one. [MathOverflow question](https://mathoverflow.net/questions/500686) · [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/4c6abe51d926f4d3cc8a30fd2869d358a33b17df/statements/mo-500686.lean)

## Finite sum and remainder

The verifier bounds the first 3000000 odd summands above by −149976101 / 10^15. For k ≥ 1,

    1/(2k+1)² ≤ 1/(4k) − 1/(4(k+1)).

Consequently the absolute value of the remainder, starting at n = 6000001, is at most 1/12000000. Adding this bound gives the displayed negative rational.

## Reproduction

Run from this directory with Python 3.8 or later. All bounds use integer or rational arithmetic.

    python3 verify.py
    python3 verify.py --odd-exponent

The expected outputs are in expected.txt and expected-odd.txt. The second command checks the separate completely multiplicative convention, in which every prime whose valuation is odd contributes its sign. On the same event its series is at most −72974843 / 187500000000000.

The sieve toggles the sign on odd multiples of every negative prime and toggles it back on odd multiples of its square. Periodicity and reflection reduce the sine arguments to [0,π/2]. The verifier encloses π between adjacent multiples of 10^(−15) using Machin's identity and alternating arctangent series. The Taylor polynomials of degrees 19 and 17 bound the sine of the lower rounded angle from below and above. The sine is 1-Lipschitz, and replacing π by its lower endpoint changes the reduced angle by at most 0.5 × 10^(−15). The verifier widens each enclosure by one unit of 10^(−15), chooses an upper bound after accounting for the sign, and rounds division by n² upward.

The computation concerns independent random prime signs. It makes no assertion about zeros of the Riemann zeta function.

An independent analytic argument proves that every interval (0,η) with η>0 contains a point where the series is negative with positive probability. It uses the divergence of the reciprocal prime sum and a Mellin transform bound for the all-negative prime assignment. [Analytic proof](analytic-proof.md)
