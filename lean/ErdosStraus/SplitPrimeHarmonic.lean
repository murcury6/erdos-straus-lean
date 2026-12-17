import ErdosStraus.IdealPrimeHarmonic
import ErdosStraus.SplitPrimeFibers
import Mathlib.Analysis.PSeries

namespace ErdosStraus.SplitPrimeHarmonic

open NumberField Ideal Finset Filter Topology
open IdealPrimeHarmonic SplitPrimeFibers

variable (K : Type*) [Field K] [NumberField K]

/-- The rational prime has a degree-one prime ideal over it, expressed
by equality of the two absolute norms. -/
def Good (p : ℕ) : Prop := p.Prime ∧ ∃ P : Ideal (𝓞 K), P.IsPrime ∧
  below K P = p ∧ absNorm P = p

noncomputable def term (p : ℕ) : ℝ := by classical exact if Good K p then (p:ℝ)⁻¹ else 0

private theorem term_nonneg (p : ℕ) : 0≤term K p := by
  classical dsimp [term]; split <;> positivity

/-- The contribution from prime ideals of residue degree greater than one
is uniformly bounded by the convergent rational square reciprocal sum. -/
theorem prime_ideal_harmonic_le (X : ℕ) :
    ∑ P∈primes K X, weight K P ≤ (Module.finrank ℚ K:ℝ)*
      ((∑ p∈range (X+1), term K p) + ∑' p : ℕ, ((p:ℝ)^2)⁻¹) := by
  classical
  let S := primes K X
  let T := S.image (below K)
  let up (p : ℕ) := term K p + ((p:ℝ)^2)⁻¹
  have hS (P : Ideal (𝓞 K)) (hP : P∈S) : P.IsPrime ∧ P≠⊥ := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hP
    exact ⟨h2,((mem_bounded K).mp h1).2⟩
  have hbelow (P : Ideal (𝓞 K)) (hP : P∈S) : below K P≤X := by
    obtain ⟨hp,hn⟩ := hS P hP
    have hr := (below_prime K hp hn).one_le
    have hv : absNorm P ≤ X := ((mem_bounded K).mp (mem_filter.mp hP).1).1
    rcases norm_eq_or_sq_le K hp hn with eq | sq
    · rwa [←eq]
    · exact (Nat.le_self_pow (by decide : 2≠0) _).trans (sq.trans hv)
  have hpoint (P : Ideal (𝓞 K)) (hP : P∈S) : weight K P ≤ up (below K P) := by
    obtain ⟨hp,hn⟩ := hS P hP
    rcases norm_eq_or_sq_le K hp hn with eq | sq
    · have hg : Good K (below K P) := ⟨below_prime K hp hn,P,hp,rfl,eq⟩
      simp only [up,term,if_pos hg,weight,eq]
      exact le_add_of_nonneg_right (by positivity)
    · apply le_trans _ (le_add_of_nonneg_left (term_nonneg ..))
      apply inv_anti₀ (sq_pos_of_pos (by exact_mod_cast (below_prime K hp hn).pos))
      exact_mod_cast sq
  have hpos (p : ℕ) : 0≤up p := add_nonneg (term_nonneg ..) (by positivity)
  have ht : T⊆range (X+1) := by
    intro p hp
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hp
    exact mem_range.mpr (Nat.lt_succ_of_le (hbelow P hP))
  calc
    _ ≤ ∑ P∈S, up (below K P) := sum_le_sum hpoint
    _ = ∑ p∈T, ∑ P∈S with below K P=p, up p :=
      (Finset.sum_fiberwise_of_maps_to' (fun _ => Finset.mem_image_of_mem _) _).symm
    _ ≤ ∑ p∈T, (Module.finrank ℚ K:ℝ)*up p := by
      apply sum_le_sum; intro p hp
      obtain ⟨P,hP,rfl⟩ := mem_image.mp hp
      rw [sum_const,nsmul_eq_mul]
      have bound := selected_fiber_le K S hS _ (below_prime K (hS P hP).1 (hS P hP).2)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (hpos _)
    _ ≤ ∑ p∈range (X+1), (Module.finrank ℚ K:ℝ)*up p :=
      sum_le_sum_of_subset_of_nonneg ht (fun p _ _ => mul_nonneg (by positivity) (hpos p))
    _ ≤ _ := by
      rw [← mul_sum]; apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [up]; rw [sum_add_distrib]
      apply add_le_add_left
      exact (Real.summable_nat_pow_inv.mpr (by norm_num : 1<2)).sum_le_tsum _ (fun _ _ => by positivity)

/-- In every number field, rational primes admitting a degree-one prime
ideal contribute order log log X in reciprocal mass. -/
theorem eventually_good_prime_harmonic_lower :
    ∀ᶠ X : ℕ in atTop, Real.log (Real.log X)/(4*(Module.finrank ℚ K:ℝ)) ≤
      ∑ p∈range (X+1), term K p := by
  let d : ℝ := Module.finrank ℚ K
  have hd : 0<d := by dsimp [d]; exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  let C : ℝ := ∑' p : ℕ, ((p:ℝ)^2)⁻¹
  have ht : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_prime_ideal_harmonic_lower K,ht.eventually_ge_atTop (12*d*C)] with X h hlarge
  have he := h.trans (prime_ideal_harmonic_le K X)
  change Real.log (Real.log X)/3 ≤ d*((∑ p∈range (X+1), term K p)+C) at he
  change Real.log (Real.log X)/(4*d) ≤ _
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hlarge,he]

#print axioms eventually_good_prime_harmonic_lower

end ErdosStraus.SplitPrimeHarmonic
