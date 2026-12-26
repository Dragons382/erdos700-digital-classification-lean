# Erdős Problem 700(a): Exact Digital Classification

An unconditional Lean 4 formalization of an exact
binomial-free arithmetic formula and classification
associated with Erdős Problem 700(a).

## Main results

For a positive composite integer n, define

    f(n) = min_{2 <= k <= n/2} gcd(n, binomial(n,k)).

Let P(n) denote the largest prime divisor of n,
and Q(n) its largest prime-power divisor.

The formalization treats both interpretations of
the Erdős–Szekeres classification question.

### Exact universal formula

`Erdos700Exact.exact_formula`

For every n >= 4,

    f(n) = n / R(n),

where R(n) is explicitly constructed using prime
factorizations and Kummer digital carry counts.

No binomial coefficients occur in the definition of R.

### Exact arithmetic classification

`Erdos700Exact.classification_exact`

For every n >= 4 and every positive divisor T of n,
the equality f(n) = n/T is equivalent to an explicit
arithmetic witness-and-exclusion criterion.

The exclusion test uses minimal forbidden divisors
and modular carry counts.

### Largest-prime interpretation

`Erdos700Exact.erdos_700_parts_i`

An exact binomial-free characterization of the
composite integers satisfying

    f(n) = n/P(n).

### Original prime-power interpretation

`Erdos700Exact.erdos_700_prime_power_divisor`

An analogous characterization for

    f(n) = n/Q(n),

corresponding to the largest-prime-power terminology
in the original 1978 Erdős–Szekeres paper.

## Proof method

1. Kummer's theorem on digital carries.
2. Exact prime-factorization reduction.
3. The invariant that the reduction factor divides k.
4. A universal extremal-value formula.
5. Minimal forbidden divisor extraction.
6. Necessary and sufficient arithmetic classification.

## Verification

The original V002 proof was locally reported to
compile with Lean exit code 0 and ten clean axiom
audits in three seconds.

The permitted standard Lean axioms are:

- propext
- Classical.choice
- Quot.sound

Challenge.lean contains intentional placeholder proofs
for statement comparison.

Solution.lean contains the actual formal proofs.

Independent Palomar verification is requested.

## Scope and novelty

This artifact establishes exact arithmetic and
algorithmic characterizations for both formulations
of part (a).

It does not claim a simpler closed-form description
of the qualifying integers, nor that the original
research question has been conclusively resolved
in every intended mathematical sense.

Parts (b) and (c) are not addressed.

Research novelty, mathematical priority, and
external acceptance have not been established.

## References

- https://www.erdosproblems.com/700
- https://www.renyi.hu/~p_erdos/1978-46.pdf
- https://oeis.org/A402267
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/700.lean

## Reproduction

    lake update
    lake exe cache get
    lake build
    lake env lean Solution.lean

## Authorship

Humza Anwar — human-directed, AI-assisted mathematical
research and formal proof development.

ChatGPT contributed to the arithmetic formulation,
proof construction, and Lean implementation.
The maintainer executed the local compiler checks.

License: Apache-2.0.
