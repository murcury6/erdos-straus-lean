import ErdosStraus.Construction
import ErdosStraus.Reductions

/-! Explicit integral polynomials for the non-square classes of Mordell's modulus.
The three-denominator identity on each entire progression is checked by `ring`. -/
namespace ErdosStraus

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem row_120_73 (t : ℕ) : Egyptian 4 (120*t+73) 3 := by
  apply egyptian_three (x := (20+30*t)) (y := (292+918*t+720*t^2))
    (z := (730+2295*t+1800*t^2)) <;> first | positivity | ring

private theorem row_120_97 (t : ℕ) : Egyptian 4 (120*t+97) 3 := by
  apply egyptian_three (x := (25+30*t)) (y := (4850+11820*t+7200*t^2))
    (z := (970+2364*t+1440*t^2)) <;> first | positivity | ring

private theorem row_168_73 (t : ℕ) : Egyptian 4 (168*t+73) 3 := by
  apply egyptian_three (x := (21+42*t)) (y := (146+628*t+672*t^2))
    (z := (3066+13188*t+14112*t^2)) <;> first | positivity | ring

private theorem row_168_97 (t : ℕ) : Egyptian 4 (168*t+97) 3 := by
  apply egyptian_three (x := (28+42*t)) (y := (2716+8778*t+7056*t^2))
    (z := (194+627*t+504*t^2)) <;> first | positivity | ring

private theorem row_168_145 (t : ℕ) : Egyptian 4 (168*t+145) 3 := by
  apply egyptian_three (x := (42+42*t)) (y := (3045+6573*t+3528*t^2))
    (z := (290+626*t+336*t^2)) <;> first | positivity | ring

private theorem row_24_5 (t : ℕ) : Egyptian 4 (24*t+5) 3 := by
  apply egyptian_three (x := (2+6*t)) (y := (10+78*t+144*t^2))
    (z := (5+39*t+72*t^2)) <;> first | positivity | ring

private theorem row_24_17 (t : ℕ) : Egyptian 4 (24*t+17) 3 := by
  apply egyptian_three (x := (6+6*t)) (y := (17+41*t+24*t^2))
    (z := (102+246*t+144*t^2)) <;> first | positivity | ring

private theorem row_24_7 (t : ℕ) : Egyptian 4 (24*t+7) 3 := by
  apply egyptian_three (x := (6+6*t)) (y := (3+12*t+9*t^2))
    (z := (14+90*t+144*t^2)) <;> first | positivity | ring

private theorem row_24_11 (t : ℕ) : Egyptian 4 (24*t+11) 3 := by
  apply egyptian_three (x := (12+6*t)) (y := (4+10*t+4*t^2))
    (z := (33+138*t+144*t^2)) <;> first | positivity | ring

private theorem row_24_19 (t : ℕ) : Egyptian 4 (24*t+19) 3 := by
  apply egyptian_three (x := (6+6*t)) (y := (57+129*t+72*t^2))
    (z := (38+86*t+48*t^2)) <;> first | positivity | ring

private theorem row_24_23 (t : ℕ) : Egyptian 4 (24*t+23) 3 := by
  apply egyptian_three (x := (18+6*t)) (y := (9+12*t+3*t^2))
    (z := (138+282*t+144*t^2)) <;> first | positivity | ring

private theorem row_24_13 (t : ℕ) : Egyptian 4 (24*t+13) 3 := by
  apply egyptian_three (x := (4+6*t)) (y := (52+174*t+144*t^2))
    (z := (26+87*t+72*t^2)) <;> first | positivity | ring

private theorem lift_residue {n M r : ℕ} (h : n % M = r)
    (row : ∀ t : ℕ, Egyptian 4 (M*t+r) 3) : Egyptian 4 n 3 := by
  have he := Nat.mod_add_div n M
  convert row (n/M) using 1; omega

private def survivesFour (n : ℕ) : Bool :=
  n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 &&
  n % 120 != 73 &&
  n % 120 != 97 &&
  n % 168 != 73 &&
  n % 168 != 97 &&
  n % 168 != 145 &&
  n % 24 != 5 &&
  n % 24 != 17 &&
  n % 24 != 7 &&
  n % 24 != 11 &&
  n % 24 != 19 &&
  n % 24 != 23 &&
  n % 24 != 13

private theorem failure_survives {n : ℕ} (hn : 0 < n) (hf : ¬ Egyptian 4 n 3) :
    survivesFour n = true := by
  simp only [survivesFour, Bool.and_eq_true, bne_iff_ne]
  repeat' apply And.intro
  · intro h
    apply hf
    exact egyptian_of_dvd hn (Nat.dvd_of_mod_eq_zero h)
      (egyptian_three (x := 1) (y := 2) (z := 2) (by decide : 0 < 2) (by decide) (by decide) (by decide) (by decide))
  · intro h
    apply hf
    exact egyptian_of_dvd hn (Nat.dvd_of_mod_eq_zero h)
      (egyptian_three (x := 1) (y := 6) (z := 6) (by decide : 0 < 3) (by decide) (by decide) (by decide) (by decide))
  · intro h
    apply hf
    exact egyptian_of_dvd hn (Nat.dvd_of_mod_eq_zero h)
      (egyptian_three (x := 2) (y := 4) (z := 20) (by decide : 0 < 5) (by decide) (by decide) (by decide) (by decide))
  · intro h
    apply hf
    exact egyptian_of_dvd hn (Nat.dvd_of_mod_eq_zero h)
      (egyptian_three (x := 2) (y := 28) (z := 28) (by decide : 0 < 7) (by decide) (by decide) (by decide) (by decide))
  · exact fun h => hf (lift_residue h row_120_73)
  · exact fun h => hf (lift_residue h row_120_97)
  · exact fun h => hf (lift_residue h row_168_73)
  · exact fun h => hf (lift_residue h row_168_97)
  · exact fun h => hf (lift_residue h row_168_145)
  · exact fun h => hf (lift_residue h row_24_5)
  · exact fun h => hf (lift_residue h row_24_17)
  · exact fun h => hf (lift_residue h row_24_7)
  · exact fun h => hf (lift_residue h row_24_11)
  · exact fun h => hf (lift_residue h row_24_19)
  · exact fun h => hf (lift_residue h row_24_23)
  · exact fun h => hf (lift_residue h row_24_13)

private theorem survivesFour_mod (n : ℕ) : survivesFour (n%840) = survivesFour n := by
  simp only [survivesFour, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 840),
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 840), Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 840),
    Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 840), Nat.mod_mod_of_dvd _ (by decide : 24 ∣ 840),
    Nat.mod_mod_of_dvd _ (by decide : 120 ∣ 840), Nat.mod_mod_of_dvd _ (by decide : 168 ∣ 840)]

/-- Every failure for four over a positive denominator is in the six Mordell classes. -/
theorem mordell_classes {n : ℕ} (hn : 0 < n) (hf : ¬ Egyptian 4 n 3) :
    n%840 ∈ [1,121,169,289,361,529] := by
  have table : ∀ i : Fin 840, survivesFour i = true →
      i.val ∈ [1,121,169,289,361,529] := by decide
  exact table ⟨n%840,Nat.mod_lt _ (by decide)⟩ ((survivesFour_mod n).trans (failure_survives hn hf))

theorem failure_five_4200 {n : ℕ} (hn : 2 ≤ n) (hf : ¬ Egyptian 5 n 4) :
    4200 ∣ n-1 := by
  have hm := failure_mod_one (k := 5) (by decide) hn hf
  let q := n / 5
  have he : n = 5*q+1 := by dsimp [q]; omega
  have left : ¬ Egyptian 4 (q+1) 3 := by
    intro h
    apply hf
    rw [he]
    exact child_left (k := 5) (by decide) h
  have right : ¬ Egyptian 4 (4*q+1) 3 := by
    intro h
    apply hf
    rw [he]
    exact child_right (k := 5) (by decide) h
  have table : ∀ i : Fin 840,
      (i.val+1)%840 ∈ [1,121,169,289,361,529] →
      (4*i.val+1)%840 ∈ [1,121,169,289,361,529] → i.val = 0 := by decide
  have hl := mordell_classes (by omega) left
  have hr := mordell_classes (by omega) right
  have hq := table ⟨q%840,Nat.mod_lt _ (by decide)⟩
    (by simpa [Nat.add_mod] using hl)
    (by simpa [Nat.add_mod, Nat.mul_mod] using hr)
  change q%840 = 0 at hq
  obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero hq
  exact ⟨a,by omega⟩

theorem failure_six_25200 {n : ℕ} (hn : 2 ≤ n) (hf : ¬ Egyptian 6 n 5) :
    25200 ∣ n-1 := six_modulus_of_five (M := 4200) (fun _ => failure_five_4200) hn hf

end ErdosStraus
