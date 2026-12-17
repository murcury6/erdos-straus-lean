import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring

namespace ErdosStraus.PrimePositionPoissonKernel

open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G]

/-- Fourier multiplier for three equiprobable choices: a step, its negative,
or zero. -/
noncomputable def signedFactor (χ : AddChar G ℂ) (g : G) : ℂ :=
  (1 + χ g + (-χ) g) / 3

variable [Fintype G]

/-- The covariance input for a single uniform group element. For two
nonprincipal characters its only exceptional correlations come from equality
or inversion. Both occur together at a nontrivial quadratic character. -/
theorem haar_pair (χ ψ : AddChar G ℂ) (hχ : χ ≠ 0) (hψ : ψ ≠ 0) :
    (∑ g : G, signedFactor χ g * signedFactor ψ g) / Fintype.card G =
      (1 + (if χ = ψ then 2 else 0) + (if χ = -ψ then 2 else 0)) / 9 := by
  classical
  have expand (g : G) : signedFactor χ g * signedFactor ψ g =
      (1 + χ g + (-χ) g + ψ g + (-ψ) g + (χ+ψ) g +
       (χ + -ψ) g + (-χ + ψ) g + (-χ + -ψ) g) / 9 := by
    simp only [signedFactor, AddChar.add_apply]
    ring
  simp_rw [expand]
  rw [← Finset.sum_div]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    AddChar.sum_eq_ite, if_neg hχ, if_neg hψ, neg_ne_zero.mpr hχ,
    neg_ne_zero.mpr hψ, if_false, add_zero]
  have p₁ : χ+ψ=0 ↔ χ = -ψ := add_eq_zero_iff_eq_neg
  have p₂ : χ + -ψ=0 ↔ χ=ψ := by rw [add_eq_zero_iff_eq_neg, neg_neg]
  have p₃ : -χ + ψ=0 ↔ χ=ψ := by rw [add_comm, add_eq_zero_iff_eq_neg, neg_neg, eq_comm]
  have p₄ : -χ + -ψ=0 ↔ χ = -ψ := by rw [add_eq_zero_iff_eq_neg,neg_neg,neg_eq_iff_eq_neg]
  simp only [p₁,p₂,p₃,p₄]
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  split_ifs <;> field_simp <;> ring

/-- The collision constants are 1/9, 1/3 and 5/9. -/
theorem haar_pair_cases (χ ψ : AddChar G ℂ) (hχ : χ ≠ 0) (hψ : ψ ≠ 0) :
    (∑ g : G, signedFactor χ g * signedFactor ψ g) / Fintype.card G =
      if χ = ψ ∧ χ = -ψ then 5/9 else if χ = ψ ∨ χ = -ψ then 1/3 else 1/9 := by
  classical
  rw [haar_pair χ ψ hχ hψ]
  split_ifs <;> norm_num <;> tauto

omit [AddCommGroup G] in
/-- The Fourier product for independent uniform draws at a fixed length. -/
theorem haar_word (n : ℕ) (f : G → ℂ) :
    (∑ v : Fin n → G, ∏ i, f (v i)) / (Fintype.card G : ℂ)^n =
      ((∑ g : G, f g) / Fintype.card G)^n := by
  rw [div_pow]
  congr 1
  simpa using (Fintype.prod_sum (fun (_i : Fin n) g => f g)).symm

omit [AddCommGroup G] in
/-- Poissonizing the number of independent Haar steps turns each pair
correlation μ into exp((μ−1)λ). Taking f to be a product of signedFactor
values gives the three exponential coefficients in the second moment. -/
theorem poisson_haar_word (rate : ℂ) (f : G → ℂ) :
    HasSum (fun n : ℕ =>
      (Complex.exp (-rate) * rate^n / n.factorial) *
        ((∑ v : Fin n → G, ∏ i, f (v i)) / (Fintype.card G : ℂ)^n))
      (Complex.exp (rate * (((∑ g : G, f g) / Fintype.card G)-1))) := by
  let μ := (∑ g : G, f g) / Fintype.card G
  have h := (NormedSpace.expSeries_div_hasSum_exp ℂ (rate*μ)).mul_left (Complex.exp (-rate))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add] at h
  convert h using 1
  · funext n
    rw [haar_word, mul_pow]
    dsimp [μ]
    ring
  · congr 1
    dsimp [μ]
    ring

/-- The three Poissonized correlations of the signed Fourier multiplier. -/
theorem poisson_signed_pair (rate : ℂ) (χ ψ : AddChar G ℂ) (hχ : χ ≠ 0) (hψ : ψ ≠ 0) :
    HasSum (fun n : ℕ =>
      (Complex.exp (-rate) * rate^n / n.factorial) *
        ((∑ v : Fin n → G, ∏ i, signedFactor χ (v i) * signedFactor ψ (v i)) /
          (Fintype.card G : ℂ)^n))
      (Complex.exp (rate * ((if χ = ψ ∧ χ = -ψ then (5/9 : ℂ)
        else if χ = ψ ∨ χ = -ψ then 1/3 else 1/9)-1))) := by
  simpa only [haar_pair_cases χ ψ hχ hψ] using
    poisson_haar_word rate (fun g => signedFactor χ g * signedFactor ψ g)

/-- Averaging the target over all units deletes every off-diagonal term of
the Fourier second moment, including correlations between inverse characters. -/
theorem target_average_diagonal (S : Finset (AddChar G ℂ))
    (cov : AddChar G ℂ → AddChar G ℂ → ℂ) :
    (∑ a : G, ∑ χ ∈ S, ∑ ψ ∈ S, (χ-ψ) a * cov χ ψ) / Fintype.card G =
      ∑ χ ∈ S, cov χ χ := by
  classical
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ) (t:=S), ← sum_mul, AddChar.sum_eq_ite, sub_eq_zero]
  have diag (χ : AddChar G ℂ) (hχ : χ ∈ S) :
      ∑ ψ ∈ S, (if χ = ψ then (Fintype.card G : ℂ) else 0) * cov χ ψ =
        Fintype.card G * cov χ χ := by
    simp [ite_mul,hχ]
  simp_rw [sum_congr rfl diag, ← mul_sum]
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- At a nonidentity target the generic pair contribution has coefficient
one after all nonprincipal character phases have been added. -/
theorem nonidentity_pair_sum (a : G) (ha : a ≠ 0) :
    ∑ χ ∈ univ.erase (0 : AddChar G ℂ), ∑ ψ ∈ univ.erase (0 : AddChar G ℂ),
      (χ-ψ) a = 1 := by
  classical
  have missing (g : G) (hg : g ≠ 0) :
      ∑ χ ∈ univ.erase (0 : AddChar G ℂ), χ g = -1 := by
    have h := sum_erase_add (s:=univ) (fun χ : AddChar G ℂ => χ g) (mem_univ 0)
    rw [AddChar.sum_apply_eq_zero_iff_ne_zero.mpr hg] at h
    exact eq_neg_of_add_eq_zero_left (by simpa using h)
  simp only [AddChar.sub_apply, ← mul_sum, ← sum_mul,
    missing a ha, missing (-a) (neg_ne_zero.mpr ha), neg_one_mul, neg_neg]

#print axioms haar_pair
#print axioms haar_pair_cases
#print axioms poisson_haar_word
#print axioms poisson_signed_pair
#print axioms target_average_diagonal
#print axioms nonidentity_pair_sum

end ErdosStraus.PrimePositionPoissonKernel
