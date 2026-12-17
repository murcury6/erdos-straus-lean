import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace ErdosStraus

/-- Sum of unit fractions in the rationals. Positivity is imposed by `Egyptian`. -/
def unitSum (ds : List ℕ) : ℚ := (ds.map (fun d => (1 : ℚ) / d)).sum

/-- Exactly `t` positive denominators, with repetitions allowed. -/
def Egyptian (k n t : ℕ) : Prop :=
  ∃ ds : List ℕ, ds.length = t ∧ (∀ d ∈ ds, 0 < d) ∧ (k : ℚ) / n = unitSum ds

def FiveTarget : Prop := ∀ n : ℕ, 2 ≤ n → Egyptian 5 n 4
def SixTarget : Prop := ∀ n : ℕ, 2 ≤ n → Egyptian 6 n 5

@[simp] theorem unitSum_nil : unitSum [] = 0 := rfl
@[simp] theorem unitSum_cons (d : ℕ) (ds : List ℕ) :
    unitSum (d :: ds) = 1 / (d : ℚ) + unitSum ds := rfl

@[simp] theorem unitSum_append (xs ys : List ℕ) :
    unitSum (xs ++ ys) = unitSum xs + unitSum ys := by
  simp [unitSum]

theorem unitSum_scale (m : ℕ) (ds : List ℕ) :
    unitSum (ds.map (m * ·)) = unitSum ds / m := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, unitSum_cons, ih, Nat.cast_mul, add_div]
    ring

theorem egyptian_scale {k n t m : ℕ} (hm : 0 < m) (h : Egyptian k n t) :
    Egyptian k (m * n) t := by
  obtain ⟨ds, hlen, hpos, heq⟩ := h
  refine ⟨ds.map (m * ·), by simpa using hlen, ?_, ?_⟩
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact Nat.mul_pos hm (hpos d hd)
  · rw [unitSum_scale, ← heq, Nat.cast_mul]
    ring

theorem egyptian_of_dvd {k d n t : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (h : Egyptian k d t) : Egyptian k n t := by
  obtain ⟨m, rfl⟩ := hd
  rw [Nat.mul_comm]
  exact egyptian_scale (by by_contra! hz; simp [show m = 0 by omega] at hn) h

theorem unit_split (d : ℕ) :
    (1 : ℚ) / d = 1 / (2 * (d : ℚ)) + 1 / (2 * (d : ℚ)) := by ring

theorem egyptian_split {k n t : ℕ} (ht : 0 < t) (h : Egyptian k n t) :
    Egyptian k n (t+1) := by
  obtain ⟨ds, hlen, hpos, heq⟩ := h
  cases ds with
  | nil => simp at hlen; omega
  | cons d ds =>
    have hd : 0 < d := hpos d (by simp)
    refine ⟨2*d :: 2*d :: ds, by simp_all, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · omega
      · omega
      · exact hpos x (by simp [hx])
    · rw [heq]
      simp only [unitSum_cons, Nat.cast_mul, Nat.cast_ofNat]
      rw [unit_split d]
      ring

theorem egyptian_pad {k n t u : ℕ} (ht : 0 < t) (htu : t ≤ u)
    (h : Egyptian k n t) : Egyptian k n u := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le htu
  clear htu
  induction a with
  | zero => simpa
  | succ a ih => exact egyptian_split (t := t+a) (by omega) ih

theorem egyptian_add_one {k n t : ℕ} (hn : 0 < n) (h : Egyptian k n t) :
    Egyptian (k+1) n (t+1) := by
  obtain ⟨ds, hlen, hpos, heq⟩ := h
  refine ⟨ds ++ [n], by simp [hlen], ?_, ?_⟩
  · intro d hd
    simp only [List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact hpos d hd
    · exact hn
  · simp [← heq, add_div]

theorem five_to_six {n : ℕ} (hn : 0 < n) (h : Egyptian 5 n 4) :
    Egyptian 6 n 5 := egyptian_add_one hn h

theorem targets_of_prime_five (hp : ∀ p : ℕ, p.Prime → Egyptian 5 p 4) :
    FiveTarget ∧ SixTarget := by
  have hf : FiveTarget := by
    intro n hn
    exact egyptian_of_dvd (by omega) (Nat.minFac_dvd n)
      (hp _ (Nat.minFac_prime (by omega)))
  exact ⟨hf, fun n hn => five_to_six (by omega) (hf n hn)⟩

/-- A necessary modulus reduces the unproved direction to its surviving primes. -/
theorem targets_of_residual_primes {M : ℕ}
    (outside : ∀ p : ℕ, p.Prime → ¬ M ∣ p - 1 → Egyptian 5 p 4)
    (inside : ∀ p : ℕ, p.Prime → M ∣ p - 1 → Egyptian 5 p 4) :
    FiveTarget ∧ SixTarget := by
  apply targets_of_prime_five
  intro p hp
  by_cases hc : M ∣ p - 1
  · exact inside p hp hc
  · exact outside p hp hc

end ErdosStraus
