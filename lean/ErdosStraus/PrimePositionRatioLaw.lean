import ErdosStraus.PrimePositionRatioBase
import ErdosStraus.PrimePositionBiasTransfer

namespace ErdosStraus.PrimePositionRatioLaw

open Filter PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionCRTProduct
open PrimePositionBiasTransfer PrimePositionRatioBase PrimePositionThreePowerTower
open PrimePositionOppositeBias
open scoped Topology

/-- Outside the exceptions to the signed local count formula, the observed
ratio recovers the exact valuation of p+h. -/
theorem ratio_iff {t q e p : ℕ} (hq : q.Prime) (qc : q%3=1) (law : splitLaw t 4 q p) :
    RatioAt t q e p ↔ Base t p ∧ Exact q (e+1) (gap t) p := by
  let x := (p+gap t)/(q*4)
  have step (cl : p%3=2) (dvd : q*4∣p+gap t) :
      RatioAt t q e p ↔ Exact q (e+1) (gap t) p := by
    have edge : q*4*x=p+gap t := Nat.mul_div_cancel' dvd
    obtain ⟨pos,known⟩ := law x edge cl
    rw [exact_at_quotient hq qc edge]
    refine ⟨fun h => ratio_index_unique pos known h.2.2.2,?_⟩
    intro index
    exact ⟨cl,dvd,pos,by simpa only [index] using known⟩
  constructor
  · intro h
    exact ⟨⟨h.1,(dvd_mul_left 4 q).trans h.2.1⟩,(step h.1 h.2.1).mp h⟩
  · rintro ⟨⟨cl,four⟩,val⟩
    have d : q∣p+gap t := (dvd_pow_self q (by omega : e+1≠0)).trans val.1
    have co := (split_coprime hq qc).coprime_dvd_right (by decide : 4∣12)
    exact (step cl (co.mul_dvd_of_dvd_of_dvd d four)).mpr val

/-- The e-th ratio has prime density 1/(4 q^(e+1)), at any fixed
positive power-of-three gap and any prime q congruent to one modulo three. -/
theorem ratio_atom (t e : ℕ) {q : ℕ} (hq : q.Prime) (qc : q%3=1) :
    Tendsto (primeShare (RatioAt t q e)) atTop (𝓝 (1/4/(q:ℝ)^(e+1))) := by
  have base := total (exact_factor (base_fiber t) hq (split_coprime hq qc)
    (gap_coprime_split hq qc t) (by omega : 0<e+1))
  apply transfer base (split_prime_density_zero t 4 q (by decide) (by decide) hq qc)
  intro p hp good
  exact ratio_iff hq qc (fun x edge cl => by
    have law : splitLaw t 4 q p := by by_contra bad; exact good ⟨hp,bad⟩
    exact law x edge cl)

/-- The eligible nonsquare branch itself has density 1/(4(q-1)). -/
theorem eligible_density (t : ℕ) {q : ℕ} (hq : q.Prime) (qc : q%3=1) :
    Tendsto (primeShare (fun p => Base t p ∧ q∣p+gap t)) atTop (𝓝 (1/4/((q:ℝ)-1))) := by
  have h := total (divisible (base_fiber t) hq (split_coprime hq qc)
    (gap_coprime_split hq qc t) 1)
  simpa only [pow_one,Nat.totient_prime hq,Nat.cast_sub hq.one_lt.le,Nat.cast_one] using h

/-- Conditional on admissibility and the nonsquare branch, the successive
observable ratios have geometric weights (q−1)/q^(e+1). -/
theorem conditional_ratio_atom (t e : ℕ) {q : ℕ} (hq : q.Prime) (qc : q%3=1) :
    Tendsto (relative (RatioAt t q e) (fun p => Base t p ∧ q∣p+gap t))
      atTop (𝓝 (((q:ℝ)-1)/(q:ℝ)^(e+1))) := by
  have qp : (1:ℝ)<q := by exact_mod_cast hq.one_lt
  have delta : 0<(q:ℝ)-1 := by linarith
  have mass := relative_limit (div_ne_zero (by norm_num) delta.ne' : (1/4/((q:ℝ)-1):ℝ)≠0)
    (ratio_atom t e hq qc) (eligible_density t hq qc)
  convert mass using 2 <;> field_simp <;> ring

#print axioms ratio_iff
#print axioms ratio_atom
#print axioms eligible_density
#print axioms conditional_ratio_atom

end ErdosStraus.PrimePositionRatioLaw
