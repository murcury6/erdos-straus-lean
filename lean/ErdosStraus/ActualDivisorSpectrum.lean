import ErdosStraus.DivisorAverages
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

namespace ErdosStraus.ActualDivisorSpectrum

open Finset ArithmeticFunction
open scoped ComplexConjugate

noncomputable section
variable {h : ℕ} [NeZero h]

/-- The sum of a Dirichlet character over the divisors of x². -/
def transform (χ : DirichletCharacter ℂ h) (x : ℕ) : ℂ :=
  ∑ d∈(x^2).divisors, χ d

/-- Fourier inversion counts actual divisors in a prescribed unit residue. -/
theorem count_by_characters (x : ℕ) (a : (ZMod h)ˣ) :
    (h.totient : ℂ)*(((x^2).divisors.filter fun d : ℕ => (d:ZMod h)=a).card : ℂ) =
    ∑ χ : DirichletCharacter ℂ h, χ ((a : ZMod h)⁻¹)*transform χ x := by
  classical
  simp_rw [transform,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit,
    eq_comm (a := (a : ZMod h))]
  rw [← sum_filter]
  simp [mul_comm]

omit [NeZero h] in
/-- At a prime with exponent one in x, the factor of the Fourier transform
of x² has absolute value |1 + 2 Re χ(q)|. -/
theorem three_term_factor (χ : DirichletCharacter ℂ h) (a : (ZMod h)ˣ) :
    ‖1+χ (a:ZMod h)+(χ (a:ZMod h))^2‖ = |1+2*(χ (a:ZMod h)).re| := by
  let w := χ (a:ZMod h)
  have hw : ‖w‖=1 := χ.unit_norm_eq_one a
  have hnorm : Complex.normSq w=1 := by rw [Complex.normSq_eq_norm_sq,hw]; norm_num
  have hwc : w*conj w=1 := by rw [Complex.mul_conj,hnorm]; simp
  have he : 1+w+w^2=w*((1+2*w.re : ℝ):ℂ) := by
    push_cast
    rw [Complex.re_eq_add_conj]
    linear_combination -hwc
  change ‖1+w+w^2‖ = |1+2*w.re|
  rw [he,norm_mul,hw,one_mul,Complex.norm_real,Real.norm_eq_abs]

/-- A bound for discrepancy in every unit class, in terms of the exact
nonprincipal Fourier coefficients. -/
theorem relative_discrepancy {x : ℕ} (hx : x.Coprime h) (a : (ZMod h)ˣ) :
    |(h.totient : ℝ)*(((x^2).divisors.filter fun d : ℕ => (d:ZMod h)=a).card : ℝ)
      - ((x^2).divisors.card : ℝ)| ≤
      (by classical exact ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ h), ‖transform χ x‖) := by
  classical
  have ha : IsUnit ((a : ZMod h)⁻¹) := by
    rw [ZMod.inv_coe_unit]; exact (a⁻¹).isUnit
  let f (χ : DirichletCharacter ℂ h) := χ ((a : ZMod h)⁻¹)*transform χ x
  have principal : f 1=((x^2).divisors.card:ℂ) := by
    simp only [f,MulChar.one_apply ha,one_mul,transform]
    have one (d : ℕ) (hd : d∈(x^2).divisors) : (1 : DirichletCharacter ℂ h) d=1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr
        ((hx.pow_left 2).coprime_dvd_left (Nat.mem_divisors.mp hd).1))
    simp [sum_congr rfl one]
  have inv := count_by_characters x a
  change _ = ∑ χ, f χ at inv
  have he := sum_erase_add (s:=univ) f (mem_univ (1 : DirichletCharacter ℂ h))
  rw [principal] at he
  let b : ℝ := (h.totient:ℝ)*(((x^2).divisors.filter fun d : ℕ => (d:ZMod h)=a).card : ℝ)
    - ((x^2).divisors.card : ℝ)
  have hbc : (b:ℂ) = ∑ χ∈univ.erase (1 : DirichletCharacter ℂ h), f χ := by
    dsimp only [b]; push_cast; rw [inv,←he]; ring
  change |b| ≤ _
  calc |b| = ‖(b:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]
       _ ≤ _ := by rw [hbc]; apply (norm_sum_le ..).trans
                   apply sum_le_sum; intro χ _
                   exact le_of_eq (by simp [f])

/-- Select any primes with exponent exactly one in x. Their individual
three-term Fourier factors bound the error at every prescribed unit target. -/
theorem spectral_bound {x : ℕ} (hx : 0<x) (hc : x.Coprime h) (a : (ZMod h)ˣ)
    (S : Finset ℕ) (hS : S ⊆ x.primeFactors) (hsingle : ∀ q∈S, x.factorization q=1) :
    |(h.totient : ℝ)*(((x^2).divisors.filter fun d : ℕ => (d:ZMod h)=a).card : ℝ)
      - ((x^2).divisors.card : ℝ)| ≤
      ((x^2).divisors.card:ℝ) *
      (by classical exact ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ h),
          ∏ q∈S, |1+2*(χ (q:ZMod h)).re|/3) := by
  classical
  have hcard : 0<((x^2).divisors.card:ℝ) := by
    exact_mod_cast card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by positivity⟩⟩
  rw [mul_sum]
  apply (relative_discrepancy hc a).trans
  apply sum_le_sum
  intro χ _
  have normed : ‖transform χ x‖ = ((x^2).divisors.card:ℝ) * ‖divisorAverage χ x‖ := by
    simp only [transform,divisorAverage,norm_div,Complex.norm_natCast]
    field_simp
  rw [normed]
  apply mul_le_mul_of_nonneg_left _ hcard.le
  rw [divisor_average_factors hx.ne' χ,norm_prod]
  calc
    _ ≤ ∏ q∈x.primeFactors, (if q∈S then |1+2*(χ (q:ZMod h)).re|/3 else 1) := by
      apply prod_le_prod (fun _ _ => norm_nonneg _)
      intro q hq
      split_ifs with hqS
      · let u := ZMod.unitOfCoprime q (hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hq))
        have ht := three_term_factor χ u
        simp only [u,ZMod.coe_unitOfCoprime] at ht
        rw [hsingle q hqS]
        norm_num [localAverage,Finset.sum_range_succ,norm_div,ht]
      · exact norm_local_average_le_one (χ.norm_le_one _) _
    _ = _ := by rw [Finset.prod_ite_mem,Finset.inter_eq_right.mpr hS]

#print axioms count_by_characters
#print axioms three_term_factor
#print axioms relative_discrepancy
#print axioms spectral_bound

end
end ErdosStraus.ActualDivisorSpectrum
