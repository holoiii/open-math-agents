"""Certify the finite-cylinder counterexample to MathOverflow 500686.

Run with Python 3.8+ and no dependencies. Use --odd-exponent for the
separate completely multiplicative convention.
"""
import argparse
from fractions import Fraction
from math import factorial, isqrt

PERIOD = 200_000
LIMIT = 6_000_000
SCALE = 10**15
PI_NUMERATOR = 3_141_592_653_589_793


def atan_interval(reciprocal, pairs):
    """Alternating series for arctan(1/reciprocal), bounded on both sides."""
    low = sum(Fraction((-1)**j, (2*j+1)*reciprocal**(2*j+1))
              for j in range(2*pairs))
    return low, low + Fraction(1, (4*pairs+1)*reciprocal**(4*pairs+1))


def pi_bounds():
    # Machin's identity: pi = 16 arctan(1/5) - 4 arctan(1/239).
    low_a, high_a = atan_interval(5, 8)
    low_b, high_b = atan_interval(239, 3)
    assert Fraction(PI_NUMERATOR, SCALE) < 16*low_a - 4*high_b
    assert 16*high_a - 4*low_b < Fraction(PI_NUMERATOR+1, SCALE)


def coefficient_signs(odd_exponent):
    """Store 1 for a negative coefficient, 0 for a positive one."""
    primes = bytearray([1]) * (LIMIT+1)
    primes[:2] = bytes(2)
    for p in range(2, isqrt(LIMIT)+1):
        if primes[p]:
            primes[p*p::p] = bytes((LIMIT-p*p)//p+1)

    negative = bytearray(LIMIT+1)
    fixed = 0
    negative_prime_count = 0
    for p in range(3, LIMIT+1, 2):
        if not primes[p]:
            continue
        fixed += 1
        if p % PERIOD >= PERIOD//2:
            continue
        negative_prime_count += 1
        if odd_exponent:
            q = p
            while q <= LIMIT:
                for n in range(q, LIMIT+1, 2*q):
                    negative[n] ^= 1
                q *= p
        else:
            # Odd multiples of p toggle once, those of p^2 toggle again.
            for n in range(p, LIMIT+1, 2*p):
                negative[n] ^= 1
            for n in range(p*p, LIMIT+1, 2*p*p):
                negative[n] ^= 1
    return negative, fixed, negative_prime_count


def sine_table():
    """Scaled integer enclosures for sin(2*pi*h/PERIOD) in the first quadrant."""
    pi_bounds()
    den = SCALE*PERIOD
    fac = factorial(19)
    common = fac*den**19
    powers = {j: den**(19-j) for j in range(1, 20, 2)}
    lower = [0]*(PERIOD//4+1)
    upper = lower.copy()
    for h in range(1, PERIOD//4, 2):
        t = 2*PI_NUMERATOR*h
        poly17 = sum((-1)**((j-1)//2) * (fac//factorial(j)) * t**j * powers[j]
                     for j in range(1, 18, 2))
        poly19 = poly17 - t**19
        lower[h] = (SCALE*poly19)//common - 1
        upper[h] = -((-SCALE*poly17)//common) + 1
    return lower, upper


def certify(odd_exponent):
    negative, fixed, negative_primes = coefficient_signs(odd_exponent)
    lower, upper = sine_table()
    prefix = 0
    for n in range(1, LIMIT, 2):
        h = n % PERIOD
        negative_sine = h > PERIOD//2
        if negative_sine:
            h = PERIOD-h
        if h > PERIOD//4:
            h = PERIOD//2-h
        u = -lower[h] if negative[n] ^ negative_sine else upper[h]
        prefix -= (-u)//(n*n)  # ceil(u/n^2), including negative u
    full = Fraction(prefix, SCALE) + Fraction(1, 2*LIMIT)
    print("Odd primes fixed:", fixed)
    print("Negative prime signs:", negative_primes)
    print("Prefix upper bound:", Fraction(prefix, SCALE))
    print("Full series upper bound:", full)
    assert full < 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--odd-exponent", action="store_true")
    certify(parser.parse_args().odd_exponent)
