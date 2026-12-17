import ErdosStraus.TwoShiftFrontier
import ErdosStraus.PointwiseCoverage

namespace ErdosStraus

/-- The still-needed pointwise input after imposing the exact third-shift test. -/
def ThreeShiftPrimeTarget : Prop :=
  ∀ p : ℕ, p.Prime → B5 ∣ p-1 → BothShiftsAvoidThree p →
    (∀ q : ℕ, q.Prime → q ∣ (p+9)/10 → q%9=1) → Egyptian 5 p 4

theorem targets_iff_three_shift_primes : (FiveTarget ∧ SixTarget) ↔ ThreeShiftPrimeTarget := by
  constructor
  · intro h p hp _ _ _
    exact h.1 p hp.two_le
  · intro h
    apply targets_iff_two_shift_primes.mpr
    intro p hp hB htwo
    by_cases hrest : ∀ q : ℕ, q.Prime → q ∣ (p+9)/10 → q%9=1
    · exact h p hp hB htwo hrest
    push_neg at hrest
    have h90 : 90 ∣ B5 := by
      rw [B5_eq_primorial]
      exact dvd_mul_of_dvd_left (by decide : 90 ∣ 18918900) _
    have h90p := h90.trans hB
    have hpos := hp.pos
    have hmod : p%90=1 := by omega
    obtain ⟨ds,hlen,hd,hs⟩ := (three_with_nine_shift_iff hp hmod).mpr hrest
    apply egyptian_split (by decide : 0 < 3)
    refine ⟨(p+9)/5::ds,by simp [hlen],?_,hs⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact hd _ ha

#print axioms targets_iff_three_shift_primes

end ErdosStraus
