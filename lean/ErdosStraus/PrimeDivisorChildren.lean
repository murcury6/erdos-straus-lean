import ErdosStraus.CompositeShiftFrontier
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace ErdosStraus.PrimeDivisorChildren

/-- All divisors of a fixed failed input at numerator three equal one modulo three. -/
private theorem divisors_one {n r : ℕ} (hn : 0<n) (hr : r∣n) (h : Fails 3 n) : r%3=1 := by
  have pos := Nat.pos_of_dvd_of_pos hr hn
  by_cases small : r=1
  · simp [small]
  exact failure_mod_one (by decide : 2≤3) (by omega) (failure_at_divisor hn hr h)

/-- An unrestricted depth-two test. Both affine cofactors of a failed five input
inherit the four-term obstruction at every divisor. At the next level every
odd r=2 modulo three is forbidden from both indicated linear forms. -/
theorem forbidden_divisor {t d r : ℕ} (fail : Fails 5 (5*t+1))
    (hd : d∣t+1 ∨ d∣4*t+1) (hr : r.Coprime 4) (rmod : r%3=2) :
    ¬r∣d+3 ∧ ¬r∣3*d+1 := by
  obtain ⟨_,h4,h1⟩ := failure_intermediate_children (by decide : 2≤4) (by decide : 4<5) fail
  norm_num at h1
  have bad : Fails 4 d := hd.elim (fun e => failure_at_divisor (by positivity : 0<t+1) e h1)
    (fun e => failure_at_divisor (by positivity : 0<4*t+1) e h4)
  have pos : 0<d := hd.elim (fun e => Nat.pos_of_dvd_of_pos e (by positivity))
    (fun e => Nat.pos_of_dvd_of_pos e (by positivity))
  have dmod : d%4=1 := by
    by_cases small : d=1
    · simp [small]
    exact failure_mod_one (by decide : 2≤4) (by omega) bad
  let u := d/4
  have du : d=4*u+1 := by dsimp [u]; omega
  rw [du] at bad
  obtain ⟨_,h3,h1'⟩ := failure_intermediate_children (by decide : 2≤3) (by decide : 3<4) bad
  norm_num at h1'
  constructor
  · intro e
    rw [show d+3=4*(u+1) by omega] at e
    have := divisors_one (by positivity : 0<u+1) (hr.dvd_of_dvd_mul_left e) h1'
    omega
  · intro e
    rw [show 3*d+1=4*(3*u+1) by omega] at e
    have := divisors_one (by positivity : 0<3*u+1) (hr.dvd_of_dvd_mul_left e) h3
    omega

/-- A positive certificate for both targets directly at a prime or composite input. -/
theorem targets_of_divisor {t d r : ℕ} (hd : d∣t+1 ∨ d∣4*t+1)
    (hr : r.Coprime 4) (rmod : r%3=2) (hit : r∣d+3 ∨ r∣3*d+1) :
    Egyptian 5 (5*t+1) 4 ∧ Egyptian 6 (5*t+1) 5 := by
  have five : Egyptian 5 (5*t+1) 4 := by
    by_contra no
    have h := forbidden_divisor no hd hr rmod
    exact hit.elim h.1 h.2
  exact ⟨five,five_to_six (by positivity) five⟩

/-- Intersection with the ten older direct shifts gives an equivalent remaining
prime obligation, with the new tests at every divisor and unbounded moduli. -/
def DivisorSurvivor (p : ℕ) : Prop :=
  ∀ d r : ℕ, (d∣p/5+1 ∨ d∣4*(p/5)+1) → r.Coprime 4 → r%3=2 →
    ¬r∣d+3 ∧ ¬r∣3*d+1

theorem targets_iff_divisor_survivors : (FiveTarget ∧ SixTarget) ↔
    ∀ p : ℕ, p.Prime → B5∣p-1 → BothShiftsAvoidThree p →
      (∀ q : ℕ, q.Prime → q∣(p+9)/10 → q%9=1) →
      ¬ Nineteen.passes ((p+19)/20).primeFactorsList →
      ¬ Nineteen.passes ((19*p+1)/20).primeFactorsList →
      ¬ CompositeShift.additionalTest p → DivisorSurvivor p → Egyptian 5 p 4 := by
  constructor
  · intro h p hp _ _ _ _ _ _ _
    exact h.1 p hp.two_le
  · intro main
    apply targets_iff_composite_shift_primes.mpr
    intro p hp hB h4 h9 h19 h19' hmore
    by_contra bad
    have hm := failure_mod_one (by decide : 2≤5) hp.two_le bad
    have hbad : Fails 5 (5*(p/5)+1) := by rwa [show 5*(p/5)+1=p by omega]
    exact bad (main p hp hB h4 h9 h19 h19' hmore fun _ _ hd hr rmod =>
      forbidden_divisor hbad hd hr rmod)

#print axioms forbidden_divisor
#print axioms targets_of_divisor
#print axioms targets_iff_divisor_survivors

end ErdosStraus.PrimeDivisorChildren
