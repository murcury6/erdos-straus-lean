import ErdosStraus.PrimePositionGapPatterns

namespace ErdosStraus.PrimePositionGapPhases

open Filter PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionCRTProduct
open PrimePositionRatioLaw PrimePositionRatioBase PrimePositionGapPatterns
open PrimePositionRatioHistogram PrimePositionBiasTransfer PrimePositionThreePowerTower
open scoped Topology

/-- The phase is the distinguished position in the observable pattern,
irrespective of how far its ratio index exceeds the block exponent m. -/
def Phase (m start : ℕ) (z : Fin (7^m)) (p : ℕ) := ∃ b, Pattern m start z b p

/-- Each specified position is the distinguished phase on exactly the
same relative density of all primes. -/
theorem phase_density (m start : ℕ) (z : Fin (7^m)) :
    Tendsto (primeShare (Phase m start z)) atTop (𝓝 (1/(24*(7:ℝ)^m))) := by
  let t := 6*(start+z.val)
  have seven : Nat.Prime 7 := by decide
  have u := total (divisible (base_fiber t) seven (split_coprime seven (by decide))
    (gap_coprime_split seven (by decide) t) (m+1))
  have weight : (1/4:ℝ)/((7^(m+1):ℕ).totient:ℝ)=1/(24*7^m) := by
    rw [Nat.totient_prime_pow_succ seven]
    push_cast
    norm_num
    ring
  rw [weight] at u
  apply transfer u (bad_window start (7^m))
  intro p hp good
  have all (i : Fin (7^m)) : splitLaw (6*(start+i)) 4 7 p := by
    by_contra bad; exact good ⟨i,i.isLt,hp,bad⟩
  have test (e : ℕ) := ratio_iff (t:=t) (e:=e) seven (by decide) (all z)
  constructor
  · rintro ⟨b,pat⟩
    obtain ⟨base,ex⟩ := (test (m+b)).mp pat.1
    exact ⟨base,(pow_dvd_pow 7 (by omega : m+1≤m+b+1)).trans ex.1⟩
  · rintro ⟨base,hi⟩
    have positive : p+gap t≠0 := by have := hp.pos; omega
    have high := (seven.pow_dvd_iff_le_factorization positive).mp hi
    let b := (p+gap t).factorization 7-(m+1)
    apply Exists.intro b
    apply pinned z all
    apply (test (m+b)).mpr
    refine ⟨base,?_⟩
    unfold Exact
    rw [seven.pow_dvd_iff_le_factorization positive,seven.pow_dvd_iff_le_factorization positive]
    dsimp [b]
    omega

/-- The conditional frequency of each excess b is the same in every phase. -/
theorem conditional_excess (m start : ℕ) (z : Fin (7^m)) (b : ℕ) :
    Tendsto (relative (Pattern m start z b) (Phase m start z)) atTop
      (𝓝 (6/(7:ℝ)^(b+1))) := by
  have mass := relative_limit (by positivity : (1/(24*(7:ℝ)^m))≠0)
    (pattern_density m start z b) (phase_density m start z)
  convert mass using 2
  rw [show m+b+1=m+(b+1) by omega,pow_add]
  field_simp
  ring

/-- On the common eligible prime progression each distinguished
position has conditional frequency 1/7^m. -/
theorem conditional_phase (m start : ℕ) (z : Fin (7^m)) :
    Tendsto (relative (Phase m start z) Eligible) atTop (𝓝 (1/(7:ℝ)^m)) := by
  have eq : (fun p => Base 0 p ∧ 7∣p+gap 0)=Eligible := by
    funext p
    apply propext
    change (p%3=2 ∧ 4∣p+3) ∧ 7∣p+3 ↔ p%3=2 ∧ 28∣p+3
    omega
  have base := eligible_density 0 (by decide : Nat.Prime 7) (by decide)
  rw [eq] at base
  norm_num at base
  have mass := relative_limit (by norm_num : (1/24:ℝ)≠0)
    (phase_density m start z) base
  convert mass using 2
  ring

#print axioms phase_density
#print axioms conditional_excess
#print axioms conditional_phase

end ErdosStraus.PrimePositionGapPhases
