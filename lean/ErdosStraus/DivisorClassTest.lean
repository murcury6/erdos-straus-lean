import ErdosStraus.PrimeDivisorChildren

namespace ErdosStraus.DivisorClassTest

/-- A divisor congruent to 13 modulo 16 in either cofactor certifies
both exact lengths. Neither the input nor the divisor needs to be prime. -/
theorem targets_of_divisor_mod_sixteen {t d : ℕ}
    (hd : d ∣ t + 1 ∨ d ∣ 4 * t + 1) (hclass : d % 16 = 13) :
    Egyptian 5 (5 * t + 1) 4 ∧ Egyptian 6 (5 * t + 1) 5 := by
  let r := 6 * (d / 16) + 5
  have odd : Odd r := Nat.odd_iff.mpr (by unfold r; omega)
  have residue : r % 3 = 2 := by unfold r; omega
  have hit : r ∣ 3 * d + 1 := ⟨8, by unfold r; omega⟩
  exact PrimeDivisorChildren.targets_of_divisor hd
    (odd.coprime_two_right.pow_right 2) residue (Or.inr hit)

#print axioms targets_of_divisor_mod_sixteen

end ErdosStraus.DivisorClassTest
