import ErdosStraus.PrimePositionAP
import Mathlib.Data.Nat.Totient

namespace ErdosStraus.PrimePositionWindowModulus

open Finset Filter ArithmeticFunction
open scoped Topology

/-- Each prime power below N contributes one copy of its underlying prime. -/
def step (t : ℕ) : ℕ := if IsPrimePow t then t.minFac else 1

def modulus (N : ℕ) : ℕ := ∏ t ∈ range N, step t

private theorem step_pos (n : ℕ) : 0 < step n := by
  unfold step
  split_ifs
  · exact Nat.minFac_pos _
  · decide

theorem modulus_pos (N : ℕ) : 0 < modulus N := prod_pos fun n _ => step_pos n

theorem dvd_modulus {n N : ℕ} (hn : 0 < n) (hN : n < N) : n ∣ modulus N := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p k hp hd
  let f (i : ℕ) := p^(i+1)
  have incl : (range k).image f ⊆ range N := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have hi' := mem_range.mp hi
    apply mem_range.mpr
    exact (Nat.pow_le_pow_right hp.pos (show i+1 ≤ k by omega)).trans_lt
      ((Nat.le_of_dvd hn hd).trans_lt hN)
  have sub := prod_dvd_prod_of_subset _ _ step incl
  rw [prod_image] at sub
  · have atpow (i : ℕ) : step (f i) = p := by
      simp [step,f,isPrimePow_pow_iff (Nat.succ_ne_zero i),hp.prime.isPrimePow,
        Nat.pow_minFac (Nat.succ_ne_zero i),hp.minFac_eq]
    simpa [atpow,modulus] using sub
  · intro i _ j _ hij
    exact Nat.succ.inj ((pow_right_injective₀ hp.pos hp.ne_one) hij)

theorem log_modulus (N : ℕ) : Real.log (modulus N) =
    ∑ t ∈ range N, vonMangoldt t := by
  unfold modulus
  rw [Nat.cast_prod,Real.log_prod]
  · apply sum_congr rfl
    intro n _
    by_cases h : IsPrimePow n <;> simp [step,h,vonMangoldt_apply]
  · intro n _
    exact_mod_cast (step_pos n).ne'

theorem log_modulus_asymptotic :
    Tendsto (fun N : ℕ => Real.log (modulus N) / N) atTop (𝓝 1) := by
  have h := PrimePositionAP.mangoldt_in_class (1 : ZMod 1) isUnit_one
  simpa [log_modulus,ArithmeticFunction.vonMangoldt.residueClass,Subsingleton.elim (_ : ZMod 1) 1] using h

private theorem small_prime_divisor {p N : ℕ} (hp : p.Prime) (hd : p ∣ modulus N) :
    p < N := by
  obtain ⟨t,ht,htd⟩ := (hp.prime.dvd_finset_prod_iff step).mp hd
  by_cases h : IsPrimePow t
  · rw [step,if_pos h] at htd
    exact ((Nat.le_of_dvd (Nat.minFac_pos _) htd).trans
      (Nat.minFac_le h.pos)).trans_lt (mem_range.mp ht)
  · simp [step,h,hp.not_dvd_one] at htd

private theorem product_ratio (N : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, 2 ≤ p ∧ p ≤ N+1) :
    (∏ p ∈ S, p) ≤ (N+1) * ∏ p ∈ S, (p-1) := by
  induction N generalizing S with
  | zero =>
    have hem : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨a,b⟩ := hs p hp
      omega
    simp [hem]
  | succ N ih =>
    by_cases h : N+2 ∈ S
    · have h' := ih (S.erase (N+2)) (by
        intro p hp
        obtain ⟨ne,mem⟩ := mem_erase.mp hp
        obtain ⟨lo,hi⟩ := hs p mem
        exact ⟨lo,by omega⟩)
      have hn : N+2 ∉ S.erase (N+2) := notMem_erase _ _
      conv_lhs => rw [← insert_erase h,prod_insert hn]
      conv_rhs => rw [← insert_erase h,prod_insert hn]
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (N+2) h'
    · have h' := ih S (by
        intro p hp
        obtain ⟨lo,hi⟩ := hs p hp
        have ne : p ≠ N+2 := fun eq => h (eq ▸ hp)
        exact ⟨lo,by omega⟩)
      exact h'.trans (Nat.mul_le_mul_right _ (by omega))

theorem totient_cost (N : ℕ) : modulus N ≤ (N+1) * (modulus N).totient := by
  let q := modulus N
  let S := q.primeFactors
  have h := product_ratio N S (by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have lt := small_prime_divisor pp (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨pp.two_le,by omega⟩)
  have pos : 0 < ∏ p ∈ S, (p-1) := prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  apply Nat.le_of_mul_le_mul_right (c := ∏ p ∈ S, (p-1))
  · calc
      q * (∏ p ∈ S, (p-1)) = q.totient * (∏ p ∈ S, p) :=
        (Nat.totient_mul_prod_primeFactors q).symm
      _ ≤ q.totient * ((N+1) * ∏ p ∈ S, (p-1)) := Nat.mul_le_mul_left _ h
      _ = ((N+1) * q.totient) * (∏ p ∈ S, (p-1)) := by ring
  · exact pos

#print axioms modulus_pos
#print axioms dvd_modulus
#print axioms log_modulus
#print axioms log_modulus_asymptotic
#print axioms totient_cost

end ErdosStraus.PrimePositionWindowModulus
