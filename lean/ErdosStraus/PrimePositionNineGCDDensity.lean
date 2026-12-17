import ErdosStraus.PrimePositionNineGCD
import ErdosStraus.PrimePositionNineHalf

namespace ErdosStraus.PrimePositionNineGCDDensity

open Filter PrimePositionCounts PrimePositionDoubleLaw PrimePositionResidueDensity PrimeDensityDiagonal
open PrimePositionNineHalf
open scoped Topology

/-- At the third position the imbalance is positive and equals the gcd of the two counts. -/
def positiveGcd (p : ℕ) : Prop :=
  let I := typeICount 4 p (p/4+3)
  let II := typeIICount 4 p (p/4+3)
  I < 2*II ∧ I.gcd II = 2*II-I

theorem gcd_iff_of_mark {p : ℕ} (hp : p.Prime) (hl : 9<p) (h4 : p%4=3)
    (hm : PrimePositionNineSieve.hasFactor p) : positiveGcd p ↔ p%3=2 := by
  obtain ⟨q,hq,hv,hr⟩ := PrimePositionNineSieve.factor_at_third h4 hm
  have h3 : p%3≠0 := by
    intro hz
    have h := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  constructor
  · intro h
    have hn : ¬doubles 3 p := h.1.ne
    have := (classified_of_mark hp hl h4 hm).not.mp hn
    omega
  · exact PrimePositionNineGCD.gap_nine_gcd hp hl (by omega) hq hv hr

theorem positive_gcd_quarter :
    Tendsto (primeShare (fun p => p%4=3 ∧ positiveGcd p)) atTop (𝓝 (1/4)) :=
  quarter_of_marked_class (Or.inr rfl) (fun _ => gcd_iff_of_mark)

/-- Exactly half the primes 3 modulo 4 have positive count imbalance
equal to the gcd at the third position. -/
theorem positive_gcd_half :
    Tendsto (relative (fun p => p%4=3 ∧ positiveGcd p) (fun p => p%4=3)) atTop (𝓝 (1/2)) :=
  half_of_branch_quarter positive_gcd_quarter

#print axioms gcd_iff_of_mark
#print axioms positive_gcd_quarter
#print axioms positive_gcd_half

end ErdosStraus.PrimePositionNineGCDDensity
