import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Tactic

namespace ErdosStraus.SplitPrimeFibers

open NumberField Ideal Finset

variable (K : Type*) [Field K] [NumberField K]

/-- The rational residue characteristic of a nonzero prime ideal. -/
noncomputable def below (P : Ideal (𝓞 K)) : ℕ := absNorm (under ℤ P)

omit [NumberField K] in
theorem below_prime {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hn : P≠⊥) :
    (below K P).Prime := by
  letI := hP
  letI : NeZero P := ⟨hn⟩
  exact Nat.absNorm_under_prime P

omit [NumberField K] in
private theorem eq_under (P : Ideal (𝓞 K)) :
    span ({(below K P:ℤ)} : Set ℤ) = under ℤ P := Int.ideal_span_absNorm_eq_self _

/-- The prime ideals over a rational prime are at most the absolute degree
of the number field, including primes where ramification occurs. -/
theorem card_fiber_le (p : ℕ) (hp : p.Prime) :
    (primesOverFinset (span ({(p:ℤ)} : Set ℤ)) (𝓞 K)).card ≤ Module.finrank ℚ K := by
  classical
  let pp := span ({(p:ℤ)} : Set ℤ)
  have hnb : pp ≠ ⊥ := by simpa [pp] using (Int.natCast_ne_zero.mpr hp.ne_zero)
  letI : pp.IsMaximal := (isPrime_of_prime
    (prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp hp))).isMaximal hnb
  rw [← sum_ramification_inertia (𝓞 K) ℚ K hnb]
  change (primesOverFinset pp (𝓞 K)).card ≤ _
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro P hP
  have hm : P ∈ primesOver pp (𝓞 K) := by
    rw [← coe_primesOverFinset hnb]; exact hP
  obtain ⟨hpr,hL⟩ := hm
  letI := hpr
  letI := hL
  exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero
    (IsDedekindDomain.ramificationIdx_ne_zero_of_liesOver P hnb)
    (inertiaDeg_pos pp P).ne')

/-- At a nonzero prime ideal the rational residue characteristic divides
the ideal norm; when the norm differs it is at least the square. -/
theorem norm_eq_or_sq_le {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hn : P≠⊥) :
    absNorm P = below K P ∨ (below K P)^2 ≤ absNorm P := by
  let p := below K P
  let pp := span ({(p:ℤ)} : Set ℤ)
  have hp := below_prime K hP hn
  letI := hP
  letI : P.LiesOver pp := by change P.LiesOver (span {((below K P:ℕ):ℤ)}); rw [eq_under]; infer_instance
  have hnb : pp ≠ ⊥ := by simpa [pp,p] using (Int.natCast_ne_zero.mpr hp.ne_zero)
  letI : pp.IsMaximal := (isPrime_of_prime
    (prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp hp))).isMaximal hnb
  have he : absNorm P = p^(pp.inertiaDeg P) := by
    simpa using (absNorm_eq_pow_inertiaDeg P (Nat.prime_iff_prime_int.mp hp))
  have hpos := inertiaDeg_pos pp P
  by_cases h : pp.inertiaDeg P=1
  · left; rw [h,pow_one] at he; exact he
  · right
    rw [he]
    exact Nat.pow_le_pow_right hp.pos (by omega)

/-- Grouping an arbitrary finite set of prime ideals by rational residue
characteristic involves at most the absolute degree in each fiber. -/
theorem selected_fiber_le (S : Finset (Ideal (𝓞 K))) (hS : ∀ P∈S, P.IsPrime ∧ P≠⊥)
    (p : ℕ) (hp : p.Prime) :
    (S.filter fun P => below K P=p).card ≤ Module.finrank ℚ K := by
  classical
  apply le_trans _ (card_fiber_le K p hp)
  apply Finset.card_le_card
  intro P hP
  obtain ⟨hmem,hp'⟩ := Finset.mem_filter.mp hP
  have hnb : span ({(p:ℤ)} : Set ℤ) ≠ ⊥ := by simpa using (Int.natCast_ne_zero.mpr hp.ne_zero)
  letI : (span ({(p:ℤ)} : Set ℤ)).IsMaximal := (isPrime_of_prime
    (prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp hp))).isMaximal hnb
  rw [← Finset.mem_coe, coe_primesOverFinset hnb]
  refine ⟨(hS P hmem).1,?_⟩
  rw [← hp',eq_under]; exact over_under P

#print axioms card_fiber_le
#print axioms norm_eq_or_sq_le

end ErdosStraus.SplitPrimeFibers
