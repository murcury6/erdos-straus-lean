import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic

namespace ErdosStraus

private theorem modEq_prime_product {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q)
    {x y : ℕ} (h : ∀ q ∈ S, x ≡ y [MOD q]) : x ≡ y [MOD ∏ q ∈ S, q] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert p S hp ih =>
    have hp' := hS p (Finset.mem_insert_self _ _)
    have hs : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hc : Nat.Coprime p (∏ q ∈ S, q) := Nat.coprime_prod_right_iff.mpr
      (fun q hq => (Nat.coprime_primes hp' (hs q hq)).mpr (fun e => hp (e ▸ hq)))
    rw [Finset.prod_insert hp, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨h p (Finset.mem_insert_self _ _), ih hs (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩

/-- An interval meets at most one partial period after its complete periods.
In each period a tuple of permissible prime residues identifies at most one integer. -/
theorem count_avoiding_prime_residues_le (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (b : ℕ → ℕ) (X : ℕ) :
    ((Finset.range X).filter (fun j => ∀ q ∈ S, j % q ≠ b q % q)).card ≤
      (X / (∏ q ∈ S, q) + 1) * ∏ q ∈ S, (q - 1) := by
  classical
  let P := ∏ q ∈ S, q
  let survivors := (Finset.range X).filter (fun j => ∀ q ∈ S, j % q ≠ b q % q)
  let allowed (q : S) := (Finset.range q.val).erase (b q.val % q.val)
  let encode (j : survivors) : Fin (X / P + 1) × (∀ q : S, allowed q) :=
    ⟨⟨j.val / P, Nat.lt_succ_of_le (Nat.div_le_div_right
      (Finset.mem_range.mp (Finset.mem_filter.mp j.prop).1).le)⟩,
      fun q => ⟨j.val % q.val, Finset.mem_erase.mpr
        ⟨(Finset.mem_filter.mp j.prop).2 q.val q.prop,
          Finset.mem_range.mpr (Nat.mod_lt _ (hS q.val q.prop).pos)⟩⟩⟩
  have hinj : Function.Injective encode := by
    intro x y e
    have hdiv : x.val / P = y.val / P := congrArg (fun z => z.1.val) e
    have hmod : x.val % P = y.val % P := by
      apply modEq_prime_product hS
      intro q hq
      exact congrArg (fun z : Fin (X / P + 1) × (∀ r : S, allowed r) =>
        (z.2 ⟨q, hq⟩).val) e
    apply Subtype.ext
    calc
      x.val = x.val % P + P * (x.val / P) := (Nat.mod_add_div _ _).symm
      _ = y.val % P + P * (y.val / P) := by rw [hmod, hdiv]
      _ = y.val := Nat.mod_add_div _ _
  have hcard (q : S) : Fintype.card (allowed q) = q.val - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem]
    · simp
    · exact Finset.mem_range.mpr (Nat.mod_lt _ (hS _ q.prop).pos)
  have hprod : (∏ q : S, (q.val - 1)) = ∏ q ∈ S, (q - 1) :=
    Finset.prod_coe_sort S (fun q => q - 1)
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
    hcard, hprod] using Fintype.card_le_of_injective encode hinj

/-- Avoiding one residue for each prime in a finite set has upper density
at most the product of the local surviving proportions. -/
theorem eventually_count_avoiding_prime_residues (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (b : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((((Finset.range X).filter (fun j => ∀ q ∈ S, j % q ≠ b q % q)).card : ℕ) : ℝ)
        ≤ ((∏ q ∈ S, (1 - 1 / (q : ℝ))) + ε) * X := by
  let P := ∏ q ∈ S, q
  let A := ∏ q ∈ S, (q - 1)
  have hp : 0 < P := Finset.prod_pos fun q hq => (hS q hq).pos
  have hp' : (0 : ℝ) < P := by exact_mod_cast hp
  have hratio : (A : ℝ) / P = ∏ q ∈ S, (1 - 1 / (q : ℝ)) := by
    dsimp [A, P]
    push_cast
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    have hq' := (hS q hq).two_le
    have hpos : (0 : ℝ) < q := by exact_mod_cast (hS q hq).pos
    rw [Nat.cast_sub (by omega : 1 ≤ q)]
    push_cast
    field_simp
  obtain ⟨X₀, h₀⟩ := exists_nat_ge ((A : ℝ) / ε)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX' : (X₀ : ℝ) ≤ X := by exact_mod_cast hX
  have herror := (div_le_iff₀ hε).mp (h₀.trans hX')
  have hdiv : ((X / P : ℕ) : ℝ) ≤ (X : ℝ) / P := by
    apply (le_div_iff₀ hp').mpr
    exact_mod_cast Nat.div_mul_le_self X P
  have hbound := count_avoiding_prime_residues_le S hS b X
  change _ ≤ (X / P + 1) * A at hbound
  calc
    _ ≤ (((X / P : ℕ) : ℝ) + 1) * A := by exact_mod_cast hbound
    _ ≤ ((X : ℝ) / P + 1) * A := by gcongr
    _ = ((A : ℝ) / P) * X + A := by ring
    _ ≤ _ := by rw [hratio]; nlinarith only [herror]

end ErdosStraus
