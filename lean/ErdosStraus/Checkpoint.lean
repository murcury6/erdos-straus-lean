import ErdosStraus.Five997
import ErdosStraus.Six4999
import ErdosStraus.GeneralChildren

namespace ErdosStraus

/-- The unresolved four-term assertion restricted to the surviving prime class. -/
def ResidualFivePrimeTarget : Prop :=
  ∀ p : ℕ, p.Prime → B5 ∣ p-1 → Egyptian 5 p 4

theorem targets_iff_residual_five_primes :
    (FiveTarget ∧ SixTarget) ↔ ResidualFivePrimeTarget :=
  ⟨fun h _ hp _ => h.1 _ hp.two_le, targets_of_B5_residual⟩

/-- The checkpoint's alternative route would require necessary moduli
of unbounded size. No fixed positive n-1 can contain all of them. -/
theorem targets_of_unbounded_moduli
    (h : ∀ b : ℕ, ∃ M : ℕ, b ≤ M ∧ Necessary 5 M) : FiveTarget ∧ SixTarget := by
  have five : FiveTarget := by
    intro n hn
    obtain ⟨M,hM,hnecessary⟩ := h n
    exact egyptian_of_necessary_bound hnecessary hn hM
  exact ⟨five,fun n hn => five_to_six (by omega) (five n hn)⟩

theorem six_of_nonresidual_prime_factor {n p : ℕ} (hn : 0<n) (hp : p.Prime)
    (hd : p∣n) (hc : ¬ B6 ∣ p-1) : Egyptian 6 n 5 := by
  apply egyptian_of_dvd hn hd
  by_contra hf
  exact hc (failure_six_B6 hp.two_le hf)

/-- The checkpoint's general factorial bound with the verified modulus for six. -/
theorem necessary_above_six {k : ℕ} (hk : 6 ≤ k) :
    Necessary k (B6 * (k.factorial / (6 : ℕ).factorial)) :=
  necessary_factorial_from_six (fun _ => failure_six_B6) hk

end ErdosStraus
