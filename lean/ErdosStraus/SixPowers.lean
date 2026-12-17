import ErdosStraus.Mordell
import ErdosStraus.PolynomialCertificate

namespace ErdosStraus
open Certificate

/-! On each odd parameter t = 1 + 2j these are positive integral quadratics in j.
The checker proves the reciprocal identity by polynomial multiplication. -/

private theorem six_lift_48 {n : ℕ} (hn : 2 ≤ n) (hf : ¬ Egyptian 6 n 5)
    (hb : 48 ∣ n-1) : 96 ∣ n-1 := by
  let terms : List Poly.Term := [
    ⟨1, [4410, 17264, 16896]⟩,
    ⟨1, [15840, 61936, 60544]⟩,
    ⟨1, [132, 500, 473]⟩,
    ⟨1, [12, 28, 11]⟩,
    ⟨1, [32, 16, 0]⟩]
  exact liftMixed (q := 2) (by omega) (by decide) hb hf [.polynomial terms]
    (by decide) (by decide +revert)

private theorem six_lift_288 {n : ℕ} (hn : 2 ≤ n) (hf : ¬ Egyptian 6 n 5)
    (hb : 288 ∣ n-1) : 576 ∣ n-1 := by
  let terms : List Poly.Term := [
    ⟨1, [235824, 939930, 936576]⟩,
    ⟨1, [4624, 18326, 18157]⟩,
    ⟨1, [1156, 4454, 4288]⟩,
    ⟨1, [14739, 57120, 55296]⟩,
    ⟨1, [51, 96, 0]⟩]
  exact liftMixed (q := 2) (by omega) (by decide) hb hf [.polynomial terms]
    (by decide) (by decide +revert)

private theorem six_lift_192 {n : ℕ} (hn : 2 ≤ n) (hf : ¬ Egyptian 6 n 5)
    (hb : 192 ∣ n-1) : 384 ∣ n-1 := by
  let terms : List Poly.Term := [
    ⟨1, [105378, 419262, 417024]⟩,
    ⟨1, [2275, 8984, 8869]⟩,
    ⟨1, [850, 3266, 3136]⟩,
    ⟨1, [19686, 76224, 73728]⟩,
    ⟨1, [34, 64, 0]⟩]
  exact liftMixed (q := 2) (by omega) (by decide) hb hf [.polynomial terms]
    (by decide) (by decide +revert)

theorem failure_six_201600 {n : ℕ} (hn : 2 ≤ n) (hf : ¬ Egyptian 6 n 5) :
    201600 ∣ n-1 := by
  have h₀ := failure_six_25200 hn hf
  have h₁ := six_lift_48 hn hf (dvd_trans (by decide : 48 ∣ 25200) h₀)
  have h₂ := six_lift_288 hn hf (dvd_trans (by decide : 288 ∣ Nat.lcm 96 25200)
    (Nat.lcm_dvd h₁ h₀))
  have h₃ := six_lift_192 hn hf (dvd_trans (by decide : 192 ∣ 576) h₂)
  exact Nat.lcm_dvd h₃ h₀

end ErdosStraus
