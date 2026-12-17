import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace ErdosStraus

private def smallDivisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]

private theorem prime_mem_small {p : ℕ} (hp : p.Prime) (h : p ≤ 71) : p ∈ smallDivisors := by
  have tab : (List.range 72).all (fun q => decide (q.Prime → q ∈ smallDivisors)) = true := by
    decide +kernel
  have entry := List.all_eq_true.mp tab p (List.mem_range.mpr (by omega))
  exact of_decide_eq_true entry hp

private theorem small_nonunit (p : ℕ) (hp : p ∈ smallDivisors) : p ≠ 1 := by
  have tab : smallDivisors.all (fun q => decide (q ≠ 1)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp tab p hp)

def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallDivisors.all (fun p => decide (n=p ∨ n%p ≠ 0))

theorem trialPrime_iff {n : ℕ} (hn : n ≤ 5000) : trialPrime n = true ↔ n.Prime := by
  simp only [trialPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨hn2,h⟩
    by_contra hnp
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp' : p ≤ 71 := by
      have hsq : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      by_contra! hg
      nlinarith [Nat.mul_self_le_mul_self (show 72 ≤ p by omega)]
    rcases h p (prime_mem_small hp hp') with he|he
    · exact hnp (he ▸ hp)
    · exact he (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro h
    refine ⟨h.two_le,?_⟩
    intro p hp
    by_cases he : n=p
    · exact Or.inl he
    · right
      intro hz
      rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero hz) with h1|hN
      · exact small_nonunit p hp h1
      · exact he hN.symm

/-- Exact bounded primorial computed by trial division through the square root. -/
def trialPrimorial (bound : ℕ) : ℕ := ((List.range bound).filter trialPrime).prod

/-- The bound is exclusive, matching the convention of List.range. -/
theorem primorial_eq_trial (bound : ℕ) (hb : bound ≤ 5001) :
    ((List.range bound).filter Nat.Prime).prod = trialPrimorial bound := by
  unfold trialPrimorial
  congr 1
  apply List.filter_congr
  intro x hx
  have := List.mem_range.mp hx
  have he := trialPrime_iff (by omega : x ≤ 5000)
  cases hh : trialPrime x <;> simp_all

end ErdosStraus
