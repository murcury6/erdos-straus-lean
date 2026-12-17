import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ErdosStraus.FourPrimeFourierDepth

open Finset
open scoped ComplexConjugate

noncomputable section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The distribution of a sum of independent signed steps, with half
the mass at zero and one quarter at each sign. -/
def mass : List G → G → ℝ
  | [], t => if t=0 then 1 else 0
  | a :: l, t => (mass l (t+a) + 2*mass l t + mass l (t-a))/4

def factor (χ : AddChar G ℂ) (a : G) : ℝ := (1+(χ a).re)/2

def weight (χ : AddChar G ℂ) (l : List G) : ℝ := (l.map (factor χ)).prod

/-- Number of signed choice vectors at a target, counting the three choices
separately even when their images coincide in the group. -/
def ways : List G → G → ℕ
  | [], t => if t=0 then 1 else 0
  | a :: l, t => ways l (t+a) + ways l t + ways l (t-a)

omit [Fintype G] in
private theorem mass_nonneg (l : List G) (t : G) : 0 ≤ mass l t := by
  induction l generalizing t with
  | nil => simp only [mass]; split_ifs <;> norm_num
  | cons a l ih =>
    rw [mass]
    linarith only [ih (t+a), ih t, ih (t-a)]

omit [Fintype G] in
/-- A signed vector has mass at most two to the negative number of steps. -/
theorem mass_le_ways (l : List G) (t : G) : (2 : ℝ)^l.length * mass l t ≤ ways l t := by
  induction l generalizing t with
  | nil => simp only [mass,ways,List.length_nil,pow_zero,one_mul]; split_ifs <;> norm_num
  | cons a l ih =>
    simp only [mass,ways,List.length_cons,pow_succ,Nat.cast_add]
    have hpos : 0 ≤ (2:ℝ)^l.length := by positivity
    nlinarith only [ih (t+a),ih t,ih (t-a),
      mul_nonneg hpos (mass_nonneg l (t+a)),mul_nonneg hpos (mass_nonneg l (t-a))]

omit [DecidableEq G] in
theorem weight_nonneg (χ : AddChar G ℂ) (l : List G) : 0 ≤ weight χ l := by
  induction l with
  | nil => simp [weight]
  | cons a l ih =>
    have h := (abs_le.mp (Complex.abs_re_le_norm (χ a))).1
    rw [χ.norm_apply] at h
    exact mul_nonneg (by unfold factor; linarith) ih

omit [DecidableEq G] in
private lemma factor_complex (χ : AddChar G ℂ) (a : G) :
    (factor χ a : ℂ) = (χ a + 2 + χ (-a))/4 := by
  have hc : χ (-a) = conj (χ a) := by
    exact (χ.map_neg_eq_inv a).trans (χ.inv_apply_eq_conj a)
  rw [factor,hc]
  push_cast
  rw [Complex.re_eq_add_conj]
  ring

/-- Fourier inversion for the entire distribution, at every target. -/
theorem fourier_mass (l : List G) (t : G) :
    (Fintype.card G : ℂ) * (mass l t : ℂ) =
      ∑ χ : AddChar G ℂ, (weight χ l : ℂ) * χ t := by
  induction l generalizing t with
  | nil =>
    simp only [weight,List.map_nil,List.prod_nil,Complex.ofReal_one,one_mul,
      AddChar.sum_apply_eq_ite,mass]
    split_ifs <;> simp
  | cons a l ih =>
    rw [mass]
    push_cast
    calc
      _ = ((Fintype.card G : ℂ) * (mass l (t+a):ℂ) +
          2*((Fintype.card G : ℂ)*(mass l t:ℂ)) +
          (Fintype.card G : ℂ)*(mass l (t-a):ℂ))/4 := by ring
      _ = _ := by
        rw [ih,ih,ih, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          Finset.sum_div]
        apply Finset.sum_congr rfl
        intro χ _
        simp only [weight,List.map_cons,List.prod_cons,Complex.ofReal_mul,factor_complex,
          sub_eq_add_neg,AddChar.map_add_eq_mul]
        ring

omit [Fintype G] [DecidableEq G] in
@[simp] private theorem weight_principal (l : List G) : weight (0 : AddChar G ℂ) l = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change factor (0 : AddChar G ℂ) a * weight 0 l = 1
    rw [ih]
    norm_num [factor]

/-- The sum of the nontrivial nonnegative Fourier weights bounds the
relative discrepancy at every target simultaneously. -/
theorem relative_discrepancy (l : List G) (t : G) :
    |(Fintype.card G : ℝ)*mass l t - 1| ≤
      (by classical exact ∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), weight χ l) := by
  classical
  let f (χ : AddChar G ℂ) : ℂ := (weight χ l : ℂ) * χ t
  have hz : f 0 = 1 := by simp [f]
  have hsum := Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ (0 : AddChar G ℂ))
  rw [hz] at hsum
  have hinv := fourier_mass l t
  change (Fintype.card G : ℂ) * (mass l t : ℂ) = ∑ χ, f χ at hinv
  have hh : (((Fintype.card G : ℝ)*mass l t - 1 : ℝ) : ℂ) =
      ∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), f χ := by
    push_cast
    rw [hinv,←hsum]
    ring
  calc
    _ = ‖(((Fintype.card G : ℝ)*mass l t - 1 : ℝ) : ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]
    _ ≤ ∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), ‖f χ‖ := by rw [hh]; exact norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro χ _
      simp [f,χ.norm_apply,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg χ l)]

/-- Half a unit of Fourier discrepancy suffices for exponentially many
sign vectors, simultaneously at every target. -/
theorem many_ways_of_small_spectrum (l : List G) (t : G)
    (h : (by classical exact ∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), weight χ l) ≤ (1/2:ℝ)) :
    (2 : ℝ)^l.length / (2 * Fintype.card G) ≤ ways l t := by
  have hlo := (abs_le.mp ((relative_discrepancy l t).trans h)).1
  have hcard : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hm : 1 / (2*(Fintype.card G:ℝ)) ≤ mass l t := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  calc
    _ = (2:ℝ)^l.length * (1/(2*(Fintype.card G:ℝ))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hm (by positivity)).trans (mass_le_ways l t)

#print axioms fourier_mass
#print axioms relative_discrepancy
#print axioms many_ways_of_small_spectrum

end
end ErdosStraus.FourPrimeFourierDepth
