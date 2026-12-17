import ErdosStraus.TwoShiftFrontier
import ErdosStraus.ShiftFive
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace ErdosStraus

/-- Every identity progression contains a whole quadratic family that avoids
the two cofactor tests but has a three-term expansion using the shift by nine.
A single prime r and a single parameter residue a work for every j. -/
theorem third_shift_family_in_every_progression (M : ℕ) (hM : 0<M) :
    ∃ r a : ℕ, r.Prime ∧ r%72=17 ∧ ∀ j : ℕ,
      let x := M*(a+r*j)
      let n := 1+5*x^2
      M∣n-1 ∧ BothShiftsAvoidThree n ∧ r∣(n+9)/5 ∧
        Egyptian 5 n 3 ∧ Egyptian 5 n 4 ∧ Egyptian 6 n 5 := by
  have hunit : IsUnit (17 : ZMod 72) := by
    exact (ZMod.unitOfCoprime 17 (by decide : Nat.Coprime 17 72)).isUnit
  obtain ⟨r,hrM,hr,hrclass⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit (M+2)
  have hr72 : r%72=17 := (ZMod.natCast_eq_natCast_iff r 17 72).mp hrclass
  letI : Fact r.Prime := ⟨hr⟩
  obtain ⟨b,hb⟩ := (ZMod.exists_sq_eq_neg_two_iff (p:=r) (by omega)).mpr (Or.inl (by omega))
  have hcast : (M : ZMod r) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd hM ((ZMod.natCast_eq_zero_iff M r).mp h)
    omega
  let a := (b/(M:ZMod r)).val
  have ha : (a : ZMod r) = b/(M:ZMod r) := ZMod.natCast_zmod_val _
  refine ⟨r,a,hr,hr72,?_⟩
  intro j
  let x := M*(a+r*j)
  let n := 1+5*x^2
  change M∣n-1 ∧ BothShiftsAvoidThree n ∧ r∣(n+9)/5 ∧
    Egyptian 5 n 3 ∧ Egyptian 5 n 4 ∧ Egyptian 6 n 5
  have hx : (x:ZMod r)=b := by
    dsimp [x]; push_cast; rw [ha,ZMod.natCast_self,zero_mul,add_zero]; field_simp
  have hsq : r∣x^2+2 := (ZMod.natCast_eq_zero_iff ..).mp (by
    push_cast; rw [hx,pow_two,← hb]; ring)
  have hdiv : r∣(n+9)/5 := by simpa only [show (n+9)/5=x^2+2 by dsimp [n]; omega] using hsq
  have h9 := shifted_nine_ternary (p:=n) (s:=r) (k:=(r+1)/9)
    (by dsimp [n]; omega) (by omega) hdiv
  refine ⟨?_,both_shifts_avoid_three_on_quadratic x,hdiv,h9⟩
  refine ⟨5*x*(a+r*j),?_⟩
  dsimp [n]; simp only [Nat.add_sub_cancel_left]; dsimp [x]; ring

/-- Arbitrarily large members of the two-cofactor residual locus admit both
requested target lengths and even a three-term representation of 5/n. -/
theorem unbounded_third_shift_success (M L : ℕ) (hM : 0<M) :
    ∃ n : ℕ, L<n ∧ M∣n-1 ∧ BothShiftsAvoidThree n ∧
      Egyptian 5 n 3 ∧ Egyptian 5 n 4 ∧ Egyptian 6 n 5 := by
  obtain ⟨r,a,hr,_hr72,h⟩ := third_shift_family_in_every_progression M hM
  let x := M*(a+r*(L+1))
  have hx : L<x := by
    have hr1 := Nat.mul_le_mul_right (L+1) hr.one_lt.le
    have hm1 := Nat.mul_le_mul_right (a+r*(L+1)) hM
    dsimp [x]; omega
  have hx2 : x ≤ x^2 := by nlinarith [Nat.zero_le ((x-1)^2)]
  obtain ⟨hm,ha,_hd,ht⟩ := h (L+1)
  exact ⟨1+5*x^2,by omega,hm,ha,ht⟩

#print axioms third_shift_family_in_every_progression
#print axioms unbounded_third_shift_success

end ErdosStraus
