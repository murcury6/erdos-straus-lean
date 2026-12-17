-- M14 Least successful prime multipliers

-- M14.1 Both branches of the exact divisor criterion
import ErdosStraus.PrimeMultiplierComplete

-- M14.2 Distribution of the first success and composite values
import ErdosStraus.PrimeMultiplierDistribution
import ErdosStraus.PrimeMultiplierCompositeAtoms

-- M14.3 Cost of a common search cutoff
import ErdosStraus.PrimeMultiplierCost

-- M14.4 Restrict residual primes to two search ranges and certify sharp separation constants
import ErdosStraus.PrimeMultiplierResidual

-- M14.5 Force the unique divisor at competing gaps sharing a large factor
import ErdosStraus.PrimeMultiplierRigidity

-- M14.6 Isolate one successful product simultaneously at all numerators from 4 through K
import ErdosStraus.PrimeMultiplierSupport

-- M14.7 Realize all normalized residue classes and characterize periodic filters
import ErdosStraus.PrimeMultiplierResidues

-- M14.8 Defeat every fixed bound on the cofactor of a prime gap factor
import ErdosStraus.PrimeMultiplierBarrier

-- M14.9 Exclude square residues and lift unit roots to a common modulus
import ErdosStraus.PrimeMultiplierSquare
import ErdosStraus.PrimeMultiplierSquareClass

-- M14.10 Prescribe a common isolated minimum across every unit square class
import ErdosStraus.PrimeMultiplierSquareSupport

-- M14.11 Test filters depending on both the prime class and the multiplier
import ErdosStraus.PrimeMultiplierSixClasses

-- M14.12 Constrain exceptional divisors when the rigidity bound is weakened
import ErdosStraus.PrimeMultiplierCollision

-- M14.T Recover the criterion at four and disprove a uniform search guarantee
-- check computations/check-prime-multipliers.py
-- check computations/check-isolated-multipliers.py
-- check computations/check-isolation-exceptions.py
section
open ErdosStraus

-- Both divisibility branches must be available at numerator four.
example {p : ℕ} (hp : p.Prime) (large : 4 < p) :
    Egyptian 4 p 3 ↔ ∃ j : ℕ, 0 < j ∧ ∃ d : ℕ, d ∣ j ^ 2 ∧
      (if p ∣ 4 * j - 1 then (4 * j - 1) / p ∣ j + d else 4 * j - 1 ∣ p * j + d) :=
  PrimeMultiplierComplete.egyptian_iff_divisor (by decide) hp
    (fun h => large.not_ge (Nat.le_of_dvd (by decide) h))

-- Skipping 1 modulo 3 loses the guarantee even with a hundredfold allowance.
example (P B : ℕ) :
    ¬ (∀ p j : ℕ, P < p → p.Prime → p % 840 = 1 → B < j →
      PrimeMultiplierFrontier.AtMultiplier 4 p j →
      (∀ t : ℕ, 0 < t → t < j → ¬PrimeMultiplierFrontier.AtMultiplier 4 p t) →
      ∃ i : ℕ, 0 < i ∧ i ≤ 100*j ∧ PrimeMultiplierFrontier.AtMultiplier 4 p i ∧ i % 3 ≠ 1) := by
  intro guarantee
  exact (PrimeMultiplierFrontier.periodic_filter_iff (W:=3) (L:=100)
    (by decide) (by decide) (fun a => a ≠ 1) P B).mp guarantee 1 (by decide) rfl
end

#print axioms ErdosStraus.PrimeMultiplierComplete.egyptian_iff_divisor
#print axioms ErdosStraus.PrimeMultiplierFrontier.periodic_filter_iff
#print axioms ErdosStraus.PrimeMultiplierResidual.bounded_cofactor_barrier
#print axioms ErdosStraus.PrimeMultiplierResidual.isolated_all_six
#print axioms ErdosStraus.PrimeMultiplierResidual.joint_filter_iff
#print axioms ErdosStraus.PrimeMultiplierResidual.universal_iff_far
#print axioms ErdosStraus.PrimeMultiplierFrontier.collision_dichotomy
