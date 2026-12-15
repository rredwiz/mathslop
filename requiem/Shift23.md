# Informal exact test at shift 23

This is a research note, not a Lean theorem or a claim of novelty.

For a prime p = 1 mod 24, write w = (p+23)/24 and x = 6w.
The fixed x completes to a solution unless one of the following holds
(prime factors counted with multiplicity, residues modulo 23):
1. All prime factors of w are nonzero squares.
2. Exactly one prime factor is 5 or 14, and all others are 1.
3. Exactly one prime factor is 5 and one is 14, and all others are 1.

Reason: setting B=px, the factor-pair test seeks a divisor D of B² with
D/B = -1 mod 23. Every unit mod 23 is uniquely ±2^t (t mod 11);
the positive sign identifies the squares. Every occurrence of a prime
factor of B can be used with exponent -1, 0 or 1 in D/B. Reserve
2 and 3 from B=6pw (3 = 2^-3 mod 23). They supply every exponent
from -4 to 4. Thus any negative-sign product from pw works unless
its exponent is ±5. If a nonsquare exists, an obstruction forces every
nonsquare to be -2^(±5), i.e. 5 or 14. Every square factor must be 1:
both adding and subtracting its exponent must preserve the exceptional
two-element set. Three nonsquare factors suffice to produce a negative
sign and exponent 15 = 4 mod 11. Two or fewer only allow picking a
single factor for a negative sign, hence cannot work. Since p = w mod 23,
the nonsquare parity in pw is even. In the two-nonsquare case with both
in w, p must itself be 1 mod 23, so those two must have opposite residues.

Exact divisor enumeration agreed for 6,068 primes p = 1 mod 24 below
600,000. This covers both factor-pair channels rather than only
the restricted Type II test in this [prior note](https://github.com/nightwarelabz/centl/blob/main/research/erdos-straus/STRONG-ES-Q23-EXACT-FILTER.md).
It says nothing about whether a different shift works when 23 fails.
