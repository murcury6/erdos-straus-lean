import ErdosStraus.PrimePositionObservedSpectrum

namespace ErdosStraus.UpperRatioAtoms

open Finset PrimePositionBiasCylinder PrimePositionObservedSpectrum PrimePositionRowSpectrum

/-- Contribution of one prime to the ratio divided by its maximum. -/
def factor (e a : ℕ) : ℚ :=
  (2 * (e : ℚ) + 2 * (a : ℚ) + 1) / ((2 * (e : ℚ) + 1) * (2 * (a : ℚ) + 1))

theorem factor_nonneg (e a : ℕ) : 0 ≤ factor e a := by
  unfold factor
  positivity

theorem factor_le_one (e a : ℕ) : factor e a ≤ 1 := by
  rw [factor, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) e) (Nat.cast_nonneg (α := ℚ) a)]

theorem factor_le_five_ninths {e a : ℕ} (he : 0 < e) (ha : 0 < a) :
    factor e a ≤ 5 / 9 := by
  have he' : (1 : ℚ) ≤ e := by exact_mod_cast he
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  rw [factor, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr ha')]

/-- Classification of every single positive factor in the open upper third. -/
theorem single_factor_above_third {e a : ℕ} (he : 0 < e) (ha : 0 < a) :
    1 / 3 < factor e a ↔ e = 1 ∨ a = 1 ∨ (e = 2 ∧ a = 2) := by
  rw [factor, lt_div_iff₀ (by positivity)]
  constructor
  · intro h
    by_cases he1 : e = 1
    · exact Or.inl he1
    by_cases ha1 : a = 1
    · exact Or.inr (Or.inl ha1)
    have he' : (2 : ℚ) ≤ e := by exact_mod_cast (by omega : 2 ≤ e)
    have ha' : (2 : ℚ) ≤ a := by exact_mod_cast (by omega : 2 ≤ a)
    have cross := mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr ha')
    have he3 : ¬ 3 ≤ e := by
      intro H
      have H' : (3 : ℚ) ≤ e := by exact_mod_cast H
      nlinarith
    have ha3 : ¬ 3 ≤ a := by
      intro H
      have H' : (3 : ℚ) ≤ a := by exact_mod_cast H
      nlinarith
    exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rintro (h | h | ⟨h, k⟩)
    · subst e
      push_cast
      linarith
    · subst a
      push_cast
      linarith
    · subst e
      subst a
      norm_num

theorem factor_one_injective : Function.Injective (fun e : ℕ => factor e 1) := by
  intro e d h
  change factor e 1 = factor d 1 at h
  unfold factor at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  push_cast at h
  exact_mod_cast (show (e : ℚ) = d by nlinarith)

theorem exceptional_collision : factor 2 2 = 9 / 25 ∧ factor 2 2 = factor 12 1 := by
  norm_num [factor]

/-- Distinct active coordinates force the complete product below one third,
with the sharp upper bound attained by two factors of 5/9. -/
theorem two_active_bound {α : Type*} (s : Finset α) (e a : α → ℕ) {i j : α}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (hei : 0 < e i) (hai : 0 < a i)
    (hej : 0 < e j) (haj : 0 < a j) :
    (∏ q ∈ s, factor (e q) (a q)) ≤ 25 / 81 := by
  classical
  let f := fun q => factor (e q) (a q)
  let T := (s.erase i).erase j
  have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne, hj⟩
  have rest : (∏ q ∈ T, f q) ≤ 1 := by
    calc
      _ ≤ ∏ _q ∈ T, (1 : ℚ) := Finset.prod_le_prod
        (fun q _ => factor_nonneg _ _) (fun q _ => factor_le_one _ _)
      _ = _ := by simp
  calc
    _ = f i * (f j * ∏ q ∈ T, f q) := by
      dsimp only [T]
      rw [Finset.mul_prod_erase _ _ hj', Finset.mul_prod_erase _ _ hi]
    _ ≤ (5 / 9 : ℚ) * ((5 / 9 : ℚ) * 1) := by
      apply mul_le_mul (factor_le_five_ninths hei hai) _ _ (by norm_num)
      · exact mul_le_mul (factor_le_five_ninths hej haj) rest
          (Finset.prod_nonneg fun q _ => factor_nonneg _ _) (by norm_num)
      · exact mul_nonneg (factor_nonneg _ _) (Finset.prod_nonneg fun q _ => factor_nonneg _ _)
    _ = _ := by norm_num

theorem factor_comm (e a : ℕ) : factor e a = factor a e := by
  unfold factor
  rw [mul_comm (2 * (e : ℚ) + 1), add_comm (2 * (e : ℚ)) (2 * (a : ℚ))]

private theorem inactive {e a : ℕ} (h : ¬ (0 < e ∧ 0 < a)) : factor e a = 1 := by
  have cases : e = 0 ∨ a = 0 := by omega
  rcases cases with h | h
  · subst e
    simp [factor, show 2 * (a : ℚ) + 1 ≠ 0 by positivity]
  · subst a
    simp [factor, show 2 * (e : ℚ) + 1 ≠ 0 by positivity]

/-- For arbitrary finite products, the full set of possible values above
one third lies on a single rational grid, together with the endpoint one. -/
theorem product_above_third_iff {α : Type*} (s : Finset α) (e a : α → ℕ) :
    let P := ∏ q ∈ s, factor (e q) (a q)
    1 / 3 < P ↔ P = 1 ∨ ∃ m : ℕ, 0 < m ∧ P = factor m 1 := by
  classical
  dsimp only
  constructor
  · intro hP
    by_cases active : ∃ q ∈ s, 0 < e q ∧ 0 < a q
    · obtain ⟨i, hi, hei, hai⟩ := active
      have collapse : (∏ q ∈ s, factor (e q) (a q)) = factor (e i) (a i) := by
        apply Finset.prod_eq_single i
        · intro j hj hne
          apply inactive
          rintro ⟨hej, haj⟩
          have bound := two_active_bound s e a hi hj hne.symm hei hai hej haj
          linarith
        · exact fun h => False.elim (h hi)
      rw [collapse] at hP ⊢
      right
      rcases (single_factor_above_third hei hai).mp hP with h | h | ⟨h, k⟩
      · exact ⟨a i, hai, by rw [h, factor_comm]⟩
      · exact ⟨e i, hei, by rw [h]⟩
      · exact ⟨12, by decide, by rw [h, k]; exact exceptional_collision.2⟩
    · left
      exact Finset.prod_eq_one fun q hq => inactive (fun h => active ⟨q, hq, h⟩)
  · rintro (h | ⟨m, hm, h⟩)
    · rw [h]
      norm_num
    · rw [h]
      exact (single_factor_above_third hm (by decide : 0 < 1)).mpr (Or.inr (Or.inl rfl))

/-- Maximum first readout over denominator valuations for this multiplier. -/
noncomputable def rowMaximum (r : ℕ) : ℚ :=
  ∏ q ∈ splitSupport r, (2 * (r.factorization q : ℚ) + 1)

theorem normalized_observed_product {t r N p x : ℕ} (R : Row t r N p x) (hi : 1 ≤ N) :
    observed r N p x 1 / rowMaximum r =
      ∏ q ∈ splitSupport r, factor (r.factorization q) (x.factorization q) := by
  rw [observed_eq_readout R hi, readout_prod, rowMaximum, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q _
  have he : 2 * (r.factorization q : ℚ) + 1 ≠ 0 := by positivity
  have ha : 2 * (x.factorization q : ℚ) + 1 ≠ 0 := by positivity
  simp only [localSlope, factor, Nat.cast_one, mul_one]
  field_simp
  ring

/-- A witnessed row's normalized measured ratio belongs to the upper third
exactly when it is one or equals a unique member of the one-parameter grid. -/
theorem normalized_observed_above_third {t r N p x : ℕ} (R : Row t r N p x) (hi : 1 ≤ N) :
    let P := observed r N p x 1 / rowMaximum r
    1 / 3 < P ↔ P = 1 ∨ ∃! m : ℕ, 0 < m ∧ P = factor m 1 := by
  dsimp only
  have classify := product_above_third_iff (splitSupport r)
    (fun q => r.factorization q) (fun q => x.factorization q)
  dsimp only at classify
  rw [normalized_observed_product R hi, classify]
  apply or_congr_right
  constructor
  · rintro ⟨m, hm, hP⟩
    exact ⟨m, ⟨hm, hP⟩, fun d hd => factor_one_injective (hd.2.symm.trans hP)⟩
  · exact fun h => h.exists

#print axioms single_factor_above_third
#print axioms factor_one_injective
#print axioms exceptional_collision
#print axioms two_active_bound
#print axioms product_above_third_iff
#print axioms normalized_observed_above_third

end ErdosStraus.UpperRatioAtoms
