import Mathlib.Data.Set.Card
import Mathlib.Tactic

namespace ErdosStraus.SquareDivisorTail

open Finset

/-- Summing the comparison with 2/d − 2/(d+1) gives a finite,
uniform bound for the reciprocal squares starting at T. -/
private theorem reciprocal_squares (T n : ℕ) (hT : 2≤T) :
    (∑ i ∈ range n, 1/((T:ℝ)+i)^2) ≤ 2/T-2/((T:ℝ)+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ,←add_assoc]
    let d : ℝ := T+n
    have hd : 1≤d := by
      dsimp [d]; exact_mod_cast (show 1≤T+n by omega)
    have hpos : 0<d := by linarith
    have hnext : 0<d+1 := by linarith
    have hstep : 1/d^2 ≤ 2/d-2/(d+1) := by
      field_simp
      nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hd)]
    change _+1/d^2 ≤ 2/(T:ℝ)-2/(d+1)
    change _ ≤ 2/(T:ℝ)-2/d at ih
    linarith

/-- At most 2(X+h)/T integers p below X have p+h divisible by a
square with square root at least T. Primality is not required. -/
theorem count_shift (X T h : ℕ) (hh : 0<h) (hT : 2≤T) :
    (Set.ncard {p : ℕ | p<X ∧ ∃ d : ℕ, T≤d ∧ d^2∣p+h} : ℝ) ≤
      2*((X:ℝ)+h)/(T:ℝ) := by
  classical
  let N := X+h
  let A := {p : ℕ | p<X ∧ ∃ d : ℕ, T≤d ∧ d^2∣p+h}
  let F (i : ℕ) := (range (N/(T+i)^2)).image fun j => (T+i)^2*(j+1)-h
  have hsub : A ⊆ ((range N).biUnion F : Finset ℕ) := by
    rintro p ⟨hp,d,hTd,hm⟩
    have hsq : d^2≤p+h := Nat.le_of_dvd (by omega) hm
    have hdN : d<N := by
      have hh : d≤d^2 := by nlinarith [Nat.mul_le_mul_left d (show 1≤d by omega)]
      dsimp [N]; omega
    obtain ⟨v,hv⟩ := hm
    have hvpos : 0<v := by
      by_contra! hn
      simp [show v=0 by omega] at hv
      omega
    have hbound : v≤N/d^2 :=
      (Nat.le_div_iff_mul_le (pow_pos (by omega : 0<d) 2)).mpr (by rw [mul_comm,←hv]; dsimp [N]; omega)
    apply mem_biUnion.mpr
    refine ⟨d-T,mem_range.mpr (by omega),?_⟩
    dsimp only [F]
    rw [Nat.add_sub_of_le hTd]
    apply mem_image.mpr
    exact ⟨v-1,mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hvpos,←hv]; omega⟩
  have hc : A.ncard ≤ ∑ i∈range N, N/(T+i)^2 := calc
    _ ≤ _ := (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)
    _ ≤ _ := card_biUnion_le
    _ ≤ _ := sum_le_sum fun i _ => card_image_le.trans (card_range _).le
  have hdiv (i : ℕ) : ((N/(T+i)^2:ℕ):ℝ) ≤ (N:ℝ)*(1/((T:ℝ)+i)^2) := by
    rw [←mul_div_assoc,mul_one]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self N ((T+i)^2)
  have htel := reciprocal_squares T N hT
  have hsum : (∑ i ∈ range N, 1/((T:ℝ)+i)^2) ≤ (2:ℝ)/T :=
    htel.trans (sub_le_self _ (by positivity))
  change (A.ncard:ℝ)≤_
  calc
    _ ≤ ∑ i∈range N, ((N/(T+i)^2:ℕ):ℝ) := by exact_mod_cast hc
    _ ≤ _ := sum_le_sum fun i _ => hdiv i
    _ = _ := (mul_sum ..).symm
    _ ≤ (N:ℝ)*(2/T) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by dsimp [N]; push_cast; ring

/-- At most 2(X+7)/T integers p below X have p+7 divisible by a
square with square root at least T. Primality is not required. -/
theorem count (X T : ℕ) (hT : 2≤T) :
    (Set.ncard {p : ℕ | p<X ∧ ∃ d : ℕ, T≤d ∧ d^2∣p+7} : ℝ) ≤
      2*((X:ℝ)+7)/(T:ℝ) := count_shift X T 7 (by decide) hT

#print axioms count_shift

#print axioms count

end ErdosStraus.SquareDivisorTail
