import ErdosStraus.BinaryCompletionCount
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace ErdosStraus

open scoped Classical in
/-- The relative error in the principal-character approximation of the ordered
completion count is bounded by the normalized nonprincipal divisor sums. -/
theorem binary_divisor_fourier_bound {c N : ℕ} (hc : 0 < c) (hN : 0 < N)
    (hcop : N.Coprime c) :
    |((binaryCompletionDivisors c N).card : ℝ) * c.totient / ((N^2).divisors.card : ℝ) - 1|
    ≤ ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ c)),
        ‖(∑ D ∈ (N^2).divisors, χ (D : ZMod c)) / ((N^2).divisors.card : ℂ)‖ := by
  classical
  letI : NeZero c := ⟨hc.ne'⟩
  let s := (N^2).divisors
  let u : ZMod c := -(N : ZMod c)
  let A (χ : DirichletCharacter ℂ c) := ∑ D ∈ s, χ (D : ZMod c)
  let H := (binaryCompletionDivisors c N).card
  let T := s.card
  have hT : 0 < T := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by positivity⟩⟩
  have hu : IsUnit u := ((ZMod.isUnit_iff_coprime N c).mpr hcop).neg
  have hui : IsUnit u⁻¹ := isUnit_of_dvd_one ⟨u, (ZMod.inv_mul_of_unit u hu).symm⟩
  have hmod (D : ℕ) : c ∣ D+N ↔ u = (D : ZMod c) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
    dsimp [u]
    exact ⟨fun h => (eq_neg_of_add_eq_zero_left h).symm,
      fun h => by rw [← h, neg_add_cancel]⟩
  have hidentity : (H : ℂ)*c.totient = ∑ χ : DirichletCharacter ℂ c, χ u⁻¹ * A χ := by
    calc
      _ = ∑ D ∈ s, (if c ∣ D+N then (c.totient : ℂ) else 0) := by
        rw [← Finset.sum_filter]
        simp [H, binaryCompletionDivisors, s]
      _ = ∑ D ∈ s, ∑ χ : DirichletCharacter ℂ c, χ u⁻¹ * χ (D : ZMod c) := by
        apply Finset.sum_congr rfl
        intro D _
        simp only [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu, hmod D]
      _ = _ := by rw [Finset.sum_comm]; simp only [A, Finset.mul_sum]
  have hprincipal : A 1 = T := by
    dsimp only [A, T]
    calc
      _ = ∑ _D ∈ s, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro D hD
        exact MulChar.one_apply ((ZMod.isUnit_iff_coprime D c).mpr
          ((hcop.pow_left 2).of_dvd_left (Nat.dvd_of_mem_divisors hD)))
      _ = _ := by simp
  rw [Fintype.sum_eq_add_sum_compl 1, hprincipal, MulChar.one_apply hui, one_mul] at hidentity
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have herr : (H : ℂ)*c.totient/T-1 =
      ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ c)), χ u⁻¹ * (A χ/T) := by
    rw [hidentity, add_div, div_self hTc, add_sub_cancel_left]
    simp only [Finset.sum_div, mul_div_assoc]
  change |(H : ℝ)*c.totient/T-1| ≤ _
  calc
    _ = ‖(H : ℂ)*c.totient/T-1‖ := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_natCast, Complex.ofReal_one, Real.norm_eq_abs] using
        (Complex.norm_real ((H : ℝ)*c.totient/T-1)).symm
    _ ≤ ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ c)), ‖χ u⁻¹ * (A χ/T)‖ := by
      rw [herr]
      exact norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro χ _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

#print axioms binary_divisor_fourier_bound

end ErdosStraus
