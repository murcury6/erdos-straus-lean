# Erdős–Straus modules

Start with **M14** to work on the three-term equation for 4/p, **M04** for the four-term 5/p handoff, or **M17** to reproduce the near-equality result. The [verification tracker](module-tracker.md) links the proof files and recorded checks. The [research tracker](research-frontiers.md) gives the remaining mathematical obligations and examples that expose overly strong claims.

## Run a check

From `Erdos-Straus` in PowerShell, choose the scope of the check.

```powershell
.\modules.ps1 status
.\modules.ps1 verify M04.3
.\modules.ps1 verify M04
.\modules.ps1 verify
```

The commands display current status, build just the nested-divisor tests, verify the entire prime-frontier module, and verify the full project. `M04` and `M04.T` select the same whole-module test. On other platforms use `python tools/modules.py verify M04`. The runner uses Python 3.10+ and the standard library. On a fresh machine with Elan, first run `lake exe cache get` in [lean](../lean/README.md#build).

For Lean alone, run `lake build ErdosStraus.Modules.PrimeFrontier` from `lean`. A Lean caller can use the same module directly.

```lean
import ErdosStraus.Modules.PrimeFrontier

open ErdosStraus

example (t d : ℕ) (hd : d ∣ t + 1) (hc : d % 16 = 13) :
    Egyptian 5 (5 * t + 1) 4 ∧ Egyptian 6 (5 * t + 1) 5 :=
  DivisorClassTest.targets_of_divisor_mod_sixteen (Or.inl hd) hc
```

The certificate takes a divisor of either cofactor. For d = 16m + 13 the integer r = 6m + 5 is odd, r ≡ 2 modulo 3, and 3d + 1 = 8r. The theorem applies the [general divisor criterion](../lean/ErdosStraus/PrimeDivisorChildren.lean) with this r. This is a specialization of an existing exclusion. The remaining universal step is recorded under [F2.T](research-frontiers.md#f2--four-terms-for-5n-and-five-for-6n).

## Responsibilities and contracts

A numbered row in the tracker owns a group of Lean entry points. Each topic file imports those groups, uses the public statements in a typed Lean example, and prints the axiom dependencies of its main results. The table states what the caller may assume and what it receives.

| Module | Input | Output checked at the boundary |
| --- | --- | --- |
| [M01 · Foundations](../lean/ErdosStraus/Modules/Foundations.lean) | A positive scale and an exact-length witness | Scaled witnesses for both target lengths, with repetitions permitted |
| [M02 · Certificates](../lean/ErdosStraus/Modules/Certificates.lean) | Verified congruence tables and a proof on the remaining primes | A conditional implication to both universal targets |
| [M03 · Geometry](../lean/ErdosStraus/Modules/Geometry.lean) | An exact expansion and a proposed common ratio | A test for the ratio restriction, including its failure at 538561 |
| [M04 · Prime frontier](../lean/ErdosStraus/Modules/PrimeFrontier.lean) | Shifted cofactors and divisors | Certificates and exact reductions, with a case separating three terms from four at the minimum |
| [M05 · Quadratic counts](../lean/ErdosStraus/Modules/QuadraticCounts.lean) | A required multiplicity and a quadratic parameter | A progression supporting that many completions at every index |
| [M06 · Polynomial sieve](../lean/ErdosStraus/Modules/PolynomialSieve.lean) | A polynomial family and admissible shifts | Density bounds for indices with distinct strict triples |
| [M07 · Polynomial families](../lean/ErdosStraus/Modules/PolynomialFamilies.lean) | Degree, factorization and progression hypotheses | Quantitative multiplicity results and limits of fixed gaps on prime squares |
| [M08 · Binary exceptions](../lean/ErdosStraus/Modules/BinaryExceptions.lean) | A reduced two-term problem or signed factor profile | Solvability tests and extremal obstructions, including 9/21 |
| [M09 · Minimum denominators](../lean/ErdosStraus/Modules/MinimumDenominators.lean) | A prime class and its minimum first denominator | Minimum-count estimates and relative harmonic density |
| [M10 · Prime windows](../lean/ErdosStraus/Modules/PrimeWindows.lean) | A numerator and a window of first denominators | Strict Type I and II counts and a growing window with exceptional density zero |
| [M11 · Position laws](../lean/ErdosStraus/Modules/PositionLaws.lean) | A prescribed position at a prime | Exact frequencies or proved bounds, including 3/8 at the second position |
| [M12 · Runs](../lean/ErdosStraus/Modules/Runs.lean) | A progression and a run length | Progressions realizing runs, density bounds and lower counts inside dyadic intervals |
| [M13 · Scaling](../lean/ErdosStraus/Modules/Scaling.lean) | A prescribed first denominator and scale | Primitive and scaled counts, including the Type II count at every multiple of 13 |
| [M14 · Prime multipliers](../lean/ErdosStraus/Modules/PrimeMultipliers.lean) | A reduced fraction k/p, a multiplier class and a search range | Divisor tests, [isolated minima in all six classes](isolated-minima.md), limits of periodic searches and the two remaining ranges |
| [M15 · Discrepancies](../lean/ErdosStraus/Modules/Discrepancies.lean) | Two numerators or gaps at one prime | Transfer of 2II − I, power patterns and joint frequencies |
| [M16 · Inverse rows](../lean/ErdosStraus/Modules/InverseRows.lean) | Count ratios observed along a row | Slope recovery, ambiguities, curvature, stability and dependence between gaps |
| [M17 · Near equality](../lean/ErdosStraus/Modules/NearEquality.lean) | Multiplier 91, a power-of-three gap and threshold n ≥ 1 | The limiting frequency for actual Type II counts, its order of decay and a prime-size bound |

## Change and resume

1. Pick an ID in the [tracker](module-tracker.md). Its **Uses** column identifies other entry points along the import paths. Lake resolves the underlying dependencies automatically. The numbers identify responsibilities and do not prescribe a global build order.
2. For a proof change, edit the implementation linked from the row. Preserve its public statement or update its callers explicitly. To add an entry point, put its import under the appropriate `-- Mxx.y` heading. A new topic gets a file in `lean/ErdosStraus/Modules` and an import in [ProjectAudit](../lean/ErdosStraus/ProjectAudit.lean). The default [ErdosStraus](../lean/ErdosStraus.lean) import exposes all topics.
3. Record a claim and an adverse case before testing. A numbered check builds just its listed roots. The `.T` check also compiles the caller example, checks the printed axioms and runs the Python files marked `-- check` in that topic. For instance, M17.T checks the exact 50% threshold at gap three, the two-sided order estimate, and an independent enumeration of actual fractions.
4. Run `status` after editing. **Changed** means an input fingerprint differs from the recorded run. **Pending** means there is no recorded result. **Failed** or **Interrupted** points to an incomplete attempt. **Recheck** flags a consumer of a failed check. Rerun the affected checks and then the full suite. A successful full run refreshes all rows from one default build.
5. Each run gets a UTC directory in `verification/`. Its `result.json` records targets, toolchain and dependency pins, input fingerprints, outcomes and timestamps. The directory also holds `lake.log` and independent checker logs. The tracker is regenerated from those records. The [research tracker](research-frontiers.md) is edited separately when a mathematical claim or its evidence changes.

The fingerprints cover the selected Lean sources and their local import closure, the runner, Lake configuration and pins, and any selected Python checkers and their sibling helpers. Each verification compares inputs again at completion. The audit accepts only `propext`, `Classical.choice` and `Quot.sound` in reported dependencies. The pinned external Wiener source emits warnings for separate unfinished declarations. A verified row certifies the stated hypotheses and conclusions. Numerical checks provide examples and regression evidence.

Run `python tools/test_modules.py -v` to test the [tracker itself](../tools/test_modules.py). The tests simulate a proof edit, a shared checker edit, a toolchain change, incomplete axiom reports and a failed check followed by a repair. They use temporary evidence and leave the recorded runs untouched.
