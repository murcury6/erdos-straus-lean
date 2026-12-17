# Open problems and proof checks

Resume at **F1.5** for Erdős–Straus or **F2.T** for the four- and five-term questions. Each **T** row tests the complete claim. A successful build verifies the statements already in Lean. An open row needs its own proof.

| Status | Evidence required |
| --- | --- |
| Lean | A compiled declaration with its stated hypotheses and an axiom audit |
| Written | A linked argument awaiting formalization |
| Open | A remaining assertion or missing proof step |

## F1 · Three terms for 4/n

**Owner** — [PrimeMultiplierComplete.egyptian_iff_divisor](../lean/ErdosStraus/PrimeMultiplierComplete.lean) converts the prime equation to a divisor test. [Mordell’s reduction](../lean/ErdosStraus/Mordell.lean) limits possible failures to residues 1, 121, 169, 289, 361 and 529 modulo 840.

| Check | Requires | Status | Acceptance |
| --- | --- | --- | --- |
| F1.1 | Prime p with p ∤ 4 | Lean | For some j ≥ 1 and d ∣ j², put g = 4j − 1. Require g/p ∣ j + d if p ∣ g, and g ∣ pj + d otherwise. The criterion is equivalent to existence. |
| F1.2 | F1.1 | Lean | [After any fixed cutoff](../lean/ErdosStraus/PrimeMultiplierSixClasses.lean), prescribe the same isolated minimum j in any residue class across all six prime classes. The construction takes 4j = rq+1 and d = Cj, where C divides j and rq divides p+C. |
| F1.3 | F1.2 | Lean | A table depending on p mod 840 and j mod W must keep every entry to guarantee any uniform factor of the least j. Even allowing every [bounded cofactor times a prime](../lean/ErdosStraus/PrimeMultiplierBarrier.lean) fails this guarantee. |
| F1.4 | F1.2 | Written | [Count distinct attainable minima](../structure/isolated-multiplier-polynomial.md) in every progression with no other successes through j^P for any fixed P > 1. Review the sieve estimates and formalize the counting argument. |
| F1.5 | F1.1, F1.3 | Open | Use [universal_iff_far](../lean/ErdosStraus/PrimeMultiplierBarrier.lean) with B(p) = ⌊(p+3)/6⌋. A survivor can only succeed via p ∣ 4j−1 and 4j ≥ 3p+1. Prove existence of a reduced divisor certificate there, or show there are no such survivors. |
| F1.T | F1.5 | Open | Discharge the right side of universal_iff_far. The equivalence includes the prime 2, the other residue classes and scaling to all n ≥ 2. |

**Adverse case.** At p = 5, j = 4, d = 2, the reduced test gives 3 ∣ 6 while 15 ∤ 22. Dropping the divisible branch loses this witness. [Density-one success](../lean/ErdosStraus/PrimeMultiplierDistribution.lean) still permits exceptions.

**A second test.** At p = 3361 the only hits through 170 are 25 and 170. They belong to the same decomposition, seen from its two prime multiples. The first gap is 99. [Check the fractions directly](../computations/check-isolated-multipliers.py) or read the [M14 results](isolated-minima.md).

## F2 · Four terms for 5/n and five for 6/n

**Owner** — [PrimeDivisorChildren.targets_iff_divisor_survivors](../lean/ErdosStraus/PrimeDivisorChildren.lean) refines the [residual prime equivalence](../lean/ErdosStraus/Checkpoint.lean). Both lengths allow repeated positive denominators.

| Check | Requires | Status | Acceptance |
| --- | --- | --- | --- |
| F2.1 | B5 ∣ p − 1, p prime | Lean | Reduce both goals to Egyptian 5 p 4 for primes missed by all [ten shift tests](../lean/ErdosStraus/CompositeShiftFrontier.lean) and satisfying DivisorSurvivor. |
| F2.2 | F2.1 | Lean | For n = 5t + 1, if a divisor d of t + 1 or 4t + 1 equals 16m + 13, take r = 6m + 5. Then 3d + 1 = 8r, r is odd and r ≡ 2 mod 3. [targets_of_divisor_mod_sixteen](../lean/ErdosStraus/DivisorClassTest.lean) certifies both lengths even for composite n. |
| F2.T | F2.1 | Open | The test in F2.2 illustrates an existing exclusion. For every surviving prime, discharge the full right-hand side of targets_iff_divisor_survivors. Compile FiveTarget ∧ SixTarget without a residual hypothesis. |

**Adverse case.** At 538561 both lengths work, yet one generator for the stripped denominator ratios is impossible. Recheck [two_generators_attained_538561](../lean/ErdosStraus/RatioMinimum.lean) against any proposed ratio restriction.

