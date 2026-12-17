import ErdosStraus.PrimePositionCounts
import ErdosStraus.DistinctShiftWitnesses

namespace ErdosStraus.PrimePositionMarkedRun

open Finset PrimePositionCounts
open scoped Classical

private def digits (S : Finset ℕ) (f : S → Fin 3) : ℕ :=
  ∏ q : S, q.val ^ (f q).val

private def lengthParity (S : Finset ℕ) (f : S → Fin 3) : ℕ :=
  ∑ q : S, ((f q).val+1)

private def negativeWords (S : Finset ℕ) : Finset (S → Fin 3) :=
  univ.filter fun f => Odd (lengthParity S f)

private theorem word_count (S : Finset ℕ) :
    2*((negativeWords S).card:ℤ) = 3^S.card - (-1)^S.card := by
  let w (i : Fin 3) : ℤ := (-1)^(i.val+1)
  have hw : ∑ i : Fin 3, w i = -1 := by decide
  have hs : ∑ f : S → Fin 3, (-1:ℤ)^(lengthParity S f) = (-1)^S.card := by
    simp_rw [lengthParity,←prod_pow_eq_pow_sum]
    change ∑ f : S → Fin 3, ∏ q : S, w (f q) = _
    simpa only [Fintype.piFinset_univ,hw,prod_const,card_univ,Fintype.card_coe] using
      (sum_prod_piFinset (ι:=S) (univ : Finset (Fin 3)) (fun _ i => w i))
  have sign (f : S → Fin 3) : (-1:ℤ)^(lengthParity S f) =
      if Odd (lengthParity S f) then -1 else 1 := by
    split_ifs with h
    · exact h.neg_one_pow
    · exact (Nat.not_odd_iff_even.mp h).neg_one_pow
  rw [sum_congr rfl (fun f _ => sign f),sum_ite] at hs
  simp only [sum_const,nsmul_eq_mul,mul_neg,mul_one] at hs
  have total := (univ : Finset (S → Fin 3)).filter_card_add_filter_neg_card_eq_card
    (fun f => Odd (lengthParity S f))
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at total
  have tot : ((univ.filter fun f => Odd (lengthParity S f)).card:ℤ) +
      (univ.filter fun f => ¬Odd (lengthParity S f)).card = 3^S.card := by exact_mod_cast total
  unfold negativeWords
  linarith

private theorem digits_injective (S : Finset ℕ) (large : ∀ q∈S, 1<q)
    (cop : Set.Pairwise (S : Set ℕ) Nat.Coprime) :
    Function.Injective (digits S) := by
  have readDigit (f : S → Fin 3) (r : S) : (digits S f).factorization r.val.minFac =
      (f r).val * r.val.factorization r.val.minFac := by
    have pr := Nat.minFac_prime (large _ r.property).ne'
    rw [digits,Nat.factorization_prod_apply (fun (q : S) _ => pow_ne_zero (f q).val
      (by have := large _ q.property; omega)),
      sum_eq_single r]
    · simp [Nat.factorization_pow]
    · intro b _ hbr
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact (Nat.not_coprime_of_dvd_of_dvd pr.one_lt (Nat.minFac_dvd _) (pr.dvd_of_dvd_pow hd))
        (cop r.property b.property (fun e => hbr (Subtype.ext e.symm)))
    · simp
  intro f g hfg
  funext q
  apply Fin.ext
  have pr := Nat.minFac_prime (large _ q.property).ne'
  exact Nat.eq_of_mul_eq_mul_right (pr.factorization_pos_of_dvd (by have := large _ q.property; omega)
    (Nat.minFac_dvd _)) (by rw [←readDigit,←readDigit,hfg])

/-- Pairwise coprime divisors congruent to minus one suffice for the full signed
ternary count. Each digit is recovered at a prime dividing its own marker. -/
theorem coprime_marked_run_counts {k p h x : ℕ} (S : Finset ℕ) (hp : p.Prime) (hk : 2≤k)
    (hh : 3≤h) (hlt : h<p) (he : k*x=p+h) (hc : (p:ZMod h)=1)
    (cop : Set.Pairwise (S : Set ℕ) Nat.Coprime)
    (marks : ∀ q∈S, 1<q ∧ h∣q+1 ∧ q∣x) :
    typeICount k p x = 2*typeIICount k p x ∧
      (3:ℤ)^S.card - (-1)^S.card ≤ 4*(typeIICount k p x:ℤ) := by
  have nod : ¬h∣2 := fun htwo => by have := Nat.le_of_dvd (by decide : 0<2) htwo; omega
  have ratio := exact_type_ratio_of_prime_residue_one hp hk (by omega) hlt he hc
  simp only [if_neg nod,add_zero] at ratio
  refine ⟨ratio,?_⟩
  have hx : 0<x := by by_contra! hn; simp [show x=0 by omega] at he; omega
  let P := ∏ q : S, q.val
  have pd : P∣x := by
    rw [show P=∏ q∈S,q from prod_coe_sort S id]
    have aux (T : Finset ℕ) (sub : T ⊆ S) : (∏ q∈T,q) ∣ x := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert q T fresh ih =>
        rw [prod_insert fresh]
        have rest : T ⊆ S := (subset_insert ..).trans sub
        exact (Nat.coprime_prod_right_iff.mpr fun i hi =>
          cop (sub (mem_insert_self ..)) (rest hi) (fun e => fresh (e ▸ hi))).mul_dvd_of_dvd_of_dvd
          (marks _ (sub (mem_insert_self ..))).2.2 (ih rest)
    exact aux S (by rfl)
  obtain ⟨u,hu⟩ := pd
  have uPos : 0<u := by by_contra! hn; simp [show u=0 by omega] at hu; omega
  let encode (f : S → Fin 3) := digits S f*u
  have inj : Function.Injective encode := fun a b hab => digits_injective S
    (fun q hq => (marks q hq).1) cop (Nat.eq_of_mul_eq_mul_right uPos hab)
  have neg (q : S) : (q.val:ZMod h)=-1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr (marks _ q.property).2.1
  have admissible (f : S → Fin 3) (hf : f∈negativeWords S) :
      encode f∈binaryCompletionDivisors h x := by
    have parity := (mem_filter.mp hf).2
    have hd : digits S f∣P^2 := by
      unfold digits P
      rw [←prod_pow]
      exact prod_dvd_prod_of_dvd _ _ fun q _ => pow_dvd_pow _ (by have := (f q).isLt; omega)
    have castD : (digits S f:ZMod h) = (P:ZMod h)*(-1)^(lengthParity S f) := by
      unfold digits P lengthParity
      push_cast
      rw [←prod_pow_eq_pow_sum,←prod_mul_distrib]
      apply prod_congr rfl
      intro q _
      rw [neg q,pow_succ]
      ring
    apply mem_filter.mpr
    constructor
    · apply Nat.mem_divisors.mpr
      refine ⟨?_,(pow_pos hx 2).ne'⟩
      rw [hu,mul_pow]
      exact Nat.mul_dvd_mul hd (dvd_pow_self u (by decide : 2≠0))
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      change ((digits S f*u+x:ℕ):ZMod h)=0
      push_cast
      rw [castD,parity.neg_one_pow,hu,Nat.cast_mul]
      ring
  have bound : (negativeWords S).card ≤ (binaryCompletionDivisors h x).card := by
    calc
      _ = ((negativeWords S).image encode).card := (card_image_of_injective _ inj).symm
      _ ≤ _ := card_le_card (by intro d hd; obtain ⟨f,hf,rfl⟩ := mem_image.mp hd; exact admissible f hf)
  have twice := typeII_exact hp hk (by omega) hlt he
  simp only [if_neg nod,add_zero] at twice
  rw [←twice] at bound
  have cnt : ((negativeWords S).card:ℤ) ≤ 2*(typeIICount k p x:ℤ) := by exact_mod_cast bound
  linarith [word_count S]

/-- The signed ternary exponent choices on distinct minus-one prime factors
give a lower bound for the actual strict representation counts. -/
theorem marked_run_counts {k p h x : ℕ} (S : Finset ℕ) (hp : p.Prime) (hk : 2≤k)
    (hh : 3≤h) (hlt : h<p) (he : k*x=p+h) (hc : (p:ZMod h)=1)
    (marks : ∀ q∈S, q.Prime ∧ h∣q+1 ∧ q∣x) :
    typeICount k p x = 2*typeIICount k p x ∧
      (3:ℤ)^S.card - (-1)^S.card ≤ 4*(typeIICount k p x:ℤ) := by
  apply coprime_marked_run_counts S hp hk hh hlt he hc
  · exact fun i hi j hj ne => (Nat.coprime_primes (marks i hi).1 (marks j hj).1).mpr ne
  · exact fun q hq => ⟨(marks q hq).1.one_lt,(marks q hq).2⟩

/-- The construction supplies its distinct prime factors directly on the shift p+h. -/
theorem marked_run_counts_of_shift {k p h x : ℕ} (S : Finset ℕ) (hp : p.Prime) (hk : 2≤k)
    (hh : 3≤h) (hlt : h<p) (he : k*x=p+h) (hc : (p:ZMod h)=1)
    (marks : ∀ q∈S, q.Prime ∧ h∣q+1 ∧ q.Coprime k ∧ q∣p+h) :
    typeICount k p x = 2*typeIICount k p x ∧
      (3:ℤ)^S.card - (-1)^S.card ≤ 4*(typeIICount k p x:ℤ) := by
  apply marked_run_counts S hp hk hh hlt he hc
  intro q hq
  obtain ⟨pr,res,co,hd⟩ := marks q hq
  exact ⟨pr,res,co.dvd_of_dvd_mul_left (he ▸ hd)⟩

#print axioms coprime_marked_run_counts
#print axioms marked_run_counts
#print axioms marked_run_counts_of_shift

end ErdosStraus.PrimePositionMarkedRun
