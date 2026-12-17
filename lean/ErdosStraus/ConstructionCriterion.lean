import ErdosStraus.Construction
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.LegendreSymbol.Basic

namespace ErdosStraus

/-- Existence of positive parameters for the three-term identity in `Construction`. -/
def ConstructionParameters (n : ℕ) : Prop :=
  ∃ V r D a : ℕ, 0 < V ∧ 0 < r ∧ 0 < D ∧ 0 < a ∧
    5 * V = 4 * n + 1 ∧ V = r * D ∧ 4 * a = r + 1

/-- A product congruent to three modulo four has a prime divisor in that class. -/
theorem exists_prime_three_mod_four_of_mod_four {m : ℕ} (hm : m % 4 = 3) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 4 = 3 := by
  induction m using induction_on_primes with
  | zero => contradiction
  | one => contradiction
  | prime_mul p m hp ih =>
    have split : ∀ a b : Fin 4, (a.val * b.val) % 4 = 3 → a.val = 3 ∨ b.val = 3 := by decide
    rw [Nat.mul_mod] at hm
    rcases split ⟨p % 4, Nat.mod_lt _ (by decide)⟩ ⟨m % 4, Nat.mod_lt _ (by decide)⟩ hm with h | h
    · exact ⟨p, hp, dvd_mul_right p m, h⟩
    · obtain ⟨q, hq, hd, hq4⟩ := ih h
      exact ⟨q, hq, dvd_mul_of_dvd_right hd p, hq4⟩

/-- The three-parameter factorization is possible exactly when the prescribed cofactor
has a prime divisor congruent to three modulo four. The input need not be prime. -/
theorem construction_parameters_iff_prime_factor {n : ℕ} (hn : n % 5 = 1) :
    ConstructionParameters n ↔ ∃ q : ℕ, q.Prime ∧ q ∣ (4 * n + 1) / 5 ∧ q % 4 = 3 := by
  constructor
  · rintro ⟨V, r, D, a, _, _, _, _, hV, hr, ha⟩
    obtain ⟨q, hq, hd, hq4⟩ := exists_prime_three_mod_four_of_mod_four (m := r) (by omega)
    have hv : (4 * n + 1) / 5 = V := by omega
    exact ⟨q, hq, hv ▸ hr ▸ dvd_mul_of_dvd_left hd D, hq4⟩
  · rintro ⟨q, hq, ⟨D, hD⟩, hq4⟩
    have hv : 5 * ((4*n+1)/5) = 4*n+1 := by omega
    have positive : 0 < D := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hD; omega
    exact ⟨(4*n+1)/5, q, D, (q+1)/4, by omega, hq.pos, positive, by omega, hv, hD, by omega⟩

/-- A prime factor of the indicated class gives both exact-length target expansions. -/
theorem targets_of_construction_prime_factor {n q : ℕ} (hn : n % 5 = 1) (hq : q.Prime)
    (hd : q ∣ (4 * n + 1) / 5) (hq4 : q % 4 = 3) : Egyptian 5 n 4 ∧ Egyptian 6 n 5 := by
  obtain ⟨V, r, D, a, hV, hr, hD, ha, h₁, h₂, h₃⟩ :=
    (construction_parameters_iff_prime_factor hn).2 ⟨q, hq, hd, hq4⟩
  exact construction_targets (by omega) hV hr hD ha h₁ h₂ h₃

/-- For `n = 1 + 5*x²` the cofactor is `(2*x)²+1`. Its prime factors cannot be three
modulo four, as that would make minus one a quadratic residue at such a prime. -/
theorem no_construction_one_add_five_sq (x : ℕ) :
    ¬ ConstructionParameters (1 + 5 * x ^ 2) := by
  intro h
  obtain ⟨q, hq, hd, hq4⟩ := (construction_parameters_iff_prime_factor (by omega)).1 h
  have he : (4 * (1 + 5*x^2) + 1) / 5 = (2*x)^2 + 1 := by
    rw [show 4 * (1 + 5*x^2) + 1 = ((2*x)^2 + 1) * 5 by ring]
    simp
  rw [he] at hd
  letI : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff ((2*x)^2 + 1) q).2 hd
  push_cast at hz
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (p := q) (eq_neg_of_add_eq_zero_left hz) hq4

/-- Every identity residue class contains arbitrarily large inputs for which the original
construction is impossible. This rules out proving coverage by these parameters alone. -/
theorem unbounded_without_construction (M : ℕ) (hM : 0 < M) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ M ∣ n - 1 ∧ n % 5 = 1 ∧ ¬ ConstructionParameters n := by
  let x := M * (B + 1)
  have hx : B < x := by
    have := Nat.mul_le_mul_right (B+1) (show 1 ≤ M by omega)
    simpa [x] using (show B < M * (B+1) by omega)
  have hxx : x ≤ x^2 := by nlinarith [Nat.zero_le ((x-1)^2)]
  refine ⟨1+5*x^2, by omega, ?_, by omega, no_construction_one_add_five_sq x⟩
  refine ⟨5 * x * (B+1), ?_⟩
  simp only [Nat.add_sub_cancel_left]
  dsimp [x]
  ring

end ErdosStraus
