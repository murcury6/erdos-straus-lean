import ErdosStraus.ConstructionCriterion
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace ErdosStraus

/-- A reduced progression inside any identity residue class admits the required number of
construction divisors at every member. For `r = 4H-1` an even power `R` is one modulo `4H`.
The residue `a = (5R-1)/4` is a unit modulo `5HR`, and the cofactor `(4p+1)/5` is divisible
by `R` throughout the progression. The odd powers of `r` give the divisors. -/
theorem progression_many_construction_divisors (H J : ℕ) (hH : 0 < H) :
    ∃ a m : ℕ, 0 < a ∧ 0 < m ∧ a.Coprime m ∧ ∀ t : ℕ,
      H ∣ (a+m*t)-1 ∧ (a+m*t)%5 = 1 ∧ ∃ f : Fin J → ℕ, Function.Injective f ∧
        ∀ i, f i ∣ (4*(a+m*t)+1)/5 ∧ f i % 4 = 3 := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
  let r := 4*h+3
  let R := (r^2)^(J+1)
  have hr : 2 ≤ r := by dsimp [r]; omega
  have hrsq : r^2 = 1 + (4*(h+1))*(4*h+2) := by dsimp [r]; ring
  have hsqmod : 1 ≡ r^2 [MOD 4*(h+1)] := by
    apply (Nat.modEq_iff_dvd' (show 1 ≤ r^2 by omega)).2
    exact ⟨4*h+2, by omega⟩
  have hf : 1 ≡ R [MOD 4*(h+1)] := by simpa [R] using hsqmod.pow (J+1)
  have hRpos : 0 < R := by dsimp [R]; positivity
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hRpos).1 hf
  have hR : R = 1 + 4*(h+1)*t := by omega
  let a := 1 + (5*(h+1))*t
  let m := (5*(h+1))*R
  have ha : 4*a+1 = 5*R := by rw [hR]; dsimp [a]; ring
  have hcop₁ : a.Coprime (5*(h+1)) := by simp [a]
  have hcop₂ : a.Coprime R := by
    have hd : R ∣ 4*a+1 := ha ▸ dvd_mul_left R 5
    exact ((Nat.coprime_mul_right_add_right a 1 4).2 (by simp)).of_dvd_right hd
  refine ⟨a, m, by dsimp [a]; positivity, by dsimp [m]; positivity, hcop₁.mul_right hcop₂, ?_⟩
  intro k
  let p := a + m*k
  have he : p = a + m*k := rfl
  have hform : p = 1 + (5*(h+1))*(t + R*k) := by rw [he]; dsimp [a,m]; ring
  have hv : (4*p+1)/5 = R * (1 + 4*(h+1)*k) := by
    have : 4*p+1 = R * (1 + 4*(h+1)*k) * 5 := by
      calc
        4*p+1 = (4*a+1) + 4*(m*k) := by rw [he]; ring
        _ = _ := by rw [ha]; dsimp [m]; ring
    rw [this, Nat.mul_div_cancel _ (by decide)]
  have hHdiv : h+1 ∣ p-1 := by
    refine ⟨5*(t+R*k), ?_⟩
    rw [hform, Nat.add_sub_cancel_left]; ring
  have hpmod : p%5 = 1 := by
    rw [hform, mul_assoc]; omega
  refine ⟨hHdiv, hpmod, fun i => r^(2*i.val+1), ?_, ?_⟩
  · intro i j heq
    have hpow := Nat.pow_right_injective hr heq
    apply Fin.ext
    omega
  · intro i
    constructor
    · change r^(2*i.val+1) ∣ (4*p+1)/5
      rw [hv]
      apply dvd_mul_of_dvd_left
      change r^(2*i.val+1) ∣ (r^2)^(J+1)
      rw [← pow_mul]
      exact pow_dvd_pow r (by have := i.isLt; omega)
    · have h₂ : r^2 ≡ 1 [MOD 4] := hsqmod.symm.of_dvd (dvd_mul_right _ _)
      have h₁ : r ≡ 3 [MOD 4] := by change (4*h+3)%4 = 3%4; omega
      have h := (h₂.pow i.val).mul h₁
      simpa [pow_succ, pow_mul] using h

/-- Dirichlet's theorem supplies arbitrarily large primes in the reduced progression above. -/
theorem exists_prime_many_construction_divisors (H J N : ℕ) (hH : 0 < H) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ H ∣ p-1 ∧ p % 5 = 1 ∧
      ∃ f : Fin J → ℕ, Function.Injective f ∧ ∀ i, f i ∣ (4*p+1)/5 ∧ f i % 4 = 3 := by
  obtain ⟨a, m, _, hm, hcop, hprogression⟩ := progression_many_construction_divisors H J hH
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨p, hgt, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime a m).2 hcop) (max N a)
  have hap : a ≤ p := (le_max_right N a).trans hgt.le
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hap).1 ((ZMod.natCast_eq_natCast_iff ..).1 hpa.symm)
  have he : a + m*k = p := by omega
  exact ⟨p, (le_max_left N a).trans_lt hgt, hp, he ▸ hprogression k⟩

end ErdosStraus
