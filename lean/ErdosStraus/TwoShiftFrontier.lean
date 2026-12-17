import ErdosStraus.Checkpoint
import ErdosStraus.ConstructionCriterion
import ErdosStraus.SecondConstruction

namespace ErdosStraus

/-- The two candidate first denominators may both leave a binary problem
whose denominator has no prime factor equal to three modulo four. -/
def BothShiftsAvoidThree (n : ℕ) : Prop :=
  ¬ ∃ q : ℕ, q.Prime ∧ q%4=3 ∧ (q∣(4*n+1)/5 ∨ q∣(n+4)/5)

def TwoShiftPrimeTarget : Prop :=
  ∀ p : ℕ, p.Prime → B5∣p-1 → BothShiftsAvoidThree p → Egyptian 5 p 4

/-- This narrows the open implication to the primes surviving the modulus
and both independent shifted-cofactor constructions. -/
theorem targets_iff_two_shift_primes :
    (FiveTarget ∧ SixTarget) ↔ TwoShiftPrimeTarget := by
  constructor
  · intro h p hp _ _
    exact h.1 p hp.two_le
  · intro h
    apply targets_of_B5_residual
    intro p hp hres
    have h20B : 20∣B5 := by
      rw [B5_eq_primorial]
      exact dvd_mul_of_dvd_left (by decide : 20∣18918900) _
    have h20 := h20B.trans hres
    have hpp := hp.pos
    have hc : p%20=1 := by omega
    by_cases hrest : BothShiftsAvoidThree p
    · exact h p hp hres hrest
    unfold BothShiftsAvoidThree at hrest
    obtain ⟨q,hq,h3,hd⟩ := not_not.mp hrest
    rcases hd with hd|hd
    · exact (targets_of_construction_prime_factor (by omega) hq hd h3).1
    · exact (targets_of_first_shift_factor hc (show 5*((p+4)/5)=p+4 by omega) hq hd h3).2.1

/-- A prime factor of x²+1 cannot be three modulo four. -/
private theorem square_shift_avoids_three (x q : ℕ) (hq : q.Prime)
    (h3 : q%4=3) : ¬q∣x^2+1 := by
  intro hd
  letI : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff (x^2+1) q).2 hd
  push_cast at hz
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (p := q) (eq_neg_of_add_eq_zero_left hz) h3

/-- Both obstructions occur simultaneously on a quadratic family. This is
a statement about the two constructions and does not assert failure of the targets. -/
theorem both_shifts_avoid_three_on_quadratic (x : ℕ) :
    BothShiftsAvoidThree (1+5*x^2) := by
  rintro ⟨q,hq,h3,hd|hd⟩
  · have hV : (4*(1+5*x^2)+1)/5 = (2*x)^2+1 := by
      rw [show 4*(1+5*x^2)+1=((2*x)^2+1)*5 by ring]; simp
    rw [hV] at hd
    exact square_shift_avoids_three (2*x) q hq h3 hd
  · have hu : (1+5*x^2+4)/5=x^2+1 := by omega
    rw [hu] at hd
    exact square_shift_avoids_three x q hq h3 hd

/-- Every identity progression contains arbitrarily large integers which
pass both prime-factor obstructions. No primality of n is asserted. -/
theorem both_shift_obstructions_in_every_progression (M L : ℕ) (hM : 0<M) :
    ∃ n : ℕ, L<n ∧ M∣n-1 ∧ BothShiftsAvoidThree n := by
  let x := M*(L+1)
  have hxl : L<x := by dsimp [x]; nlinarith [Nat.mul_le_mul_right (L+1) hM]
  have hsq : x ≤ x^2 := by nlinarith [Nat.zero_le ((x-1)^2)]
  refine ⟨1+5*x^2, by omega, ?_, both_shifts_avoid_three_on_quadratic x⟩
  refine ⟨5*x*(L+1),?_⟩
  simp only [Nat.add_sub_cancel_left]
  dsimp [x]; ring

#print axioms targets_iff_two_shift_primes
#print axioms both_shift_obstructions_in_every_progression

end ErdosStraus
