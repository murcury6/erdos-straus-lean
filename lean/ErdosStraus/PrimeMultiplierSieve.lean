import ErdosStraus.PrimeMultiplierLaw

namespace ErdosStraus.PrimeMultiplierSieve

open Filter Finset PrimeMultiplierLaw PrimeMultiplierFrontier PrimePositionCRTProduct
open PrimeDensityDiagonal PrimePositionResidueDensity
open scoped Topology Classical

private def Avoid (S : Finset ℕ) (R : ℕ → Finset ℕ) (p : ℕ) : Prop :=
  ∀ q∈S, ∀ r∈R q, ¬ p ≡ r [MOD q]

private theorem avoid_classes {t q : ℕ} {P : ℕ→Prop} {d : ℝ} (H : Fiber t P d)
    (hq : q.Prime) (hc : q.Coprime t) (R : Finset ℕ)
    (red : ∀ r∈R, r<q ∧ r.Coprime q) :
    Fiber (t*q) (fun p => P p ∧ ∀ r∈R, ¬p ≡ r [MOD q])
      (d*(1-(R.card:ℝ)/q.totient)) := by
  induction R using Finset.induction_on with
  | empty =>
    simpa using support H (fun Q h => (Nat.coprime_mul_iff_right.mp h).1)
  | @insert r S hr ih =>
    have prev := ih (fun a h => red a (mem_insert_of_mem h))
    obtain ⟨rl,rc⟩ := red r (mem_insert_self ..)
    have newly := and_class H hq.pos hc r rc
    have both := diff prev newly (by
      rintro p ⟨hp,eq⟩
      refine ⟨hp,?_⟩
      intro a ha eq'
      have al := (red a (mem_insert_of_mem ha)).1
      have same := eq.symm.trans eq'
      rw [Nat.ModEq,Nat.mod_eq_of_lt rl,Nat.mod_eq_of_lt al] at same
      exact hr (same ▸ ha))
    rw [card_insert_of_notMem hr,Nat.cast_add,Nat.cast_one,
      show d*(1-((S.card:ℝ)+1)/q.totient)=d*(1-(S.card:ℝ)/q.totient)-d/q.totient by ring]
    apply fiber_congr both
    intro p
    simp only [mem_insert,forall_eq_or_imp]
    tauto

private theorem avoid_fiber (S : Finset ℕ) (R : ℕ → Finset ℕ)
    (prime : ∀ q∈S, q.Prime) (red : ∀ q∈S, ∀ r∈R q, r<q ∧ r.Coprime q) :
    Fiber (∏ q∈S,q) (Avoid S R) (∏ q∈S,(1-((R q).card:ℝ)/q.totient)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact fiber_congr unrestricted (fun p => by simp [Avoid])
  | @insert q S hq ih =>
    have pr := prime q (mem_insert_self ..)
    have prev := ih (fun r h => prime r (mem_insert_of_mem h))
      (fun r h => red r (mem_insert_of_mem h))
    have co : q.Coprime (∏ r∈S,r) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      apply pr.coprime_iff_not_dvd.mpr
      intro d
      exact hq (((Nat.prime_dvd_prime_iff_eq pr (prime r (mem_insert_of_mem hr))).mp d) ▸ hr)
    have f := avoid_classes prev pr co (R q) (red q (mem_insert_self ..))
    rw [prod_insert hq,prod_insert hq,mul_comm q,mul_comm (1-((R q).card:ℝ)/q.totient)]
    apply fiber_congr f
    intro p
    simp [Avoid,and_comm]

private theorem share_le {E F : ℕ → Prop} (h : ∀ p, p.Prime → E p → F p) (X : ℕ) :
    primeShare E X ≤ primeShare F X := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1)
  rintro p ⟨hx,hp,he⟩
  exact ⟨hx,hp,h p hp he⟩

/-- Finite independent prime tests give a certified upper bound for the
limiting joint search tail, in any fixed progression of input primes. -/
theorem tail_le_product (K B M a : ℕ) (hM : 0<M) (S : Finset ℕ) (R : ℕ→Finset ℕ)
    (prime : ∀ q∈S, q.Prime) (red : ∀ q∈S, ∀ r∈R q, r<q ∧ r.Coprime q)
    (hits : ∀ p, p.Prime → B<p → ∀ q∈S, ∀ r∈R q, p ≡ r [MOD q] → Hit K B p) :
    tail K B M a ≤ ∏ q∈S,(1-((R q).card:ℝ)/q.totient) := by
  have small := prefix_zero B
  have bound := total (avoid_fiber S R prime red)
  have sup := PrimePositionResidueDensity.transfer (P:=fun p => Avoid S R p ∨ p≤B) bound small
    (fun p _ h => by simp [h])
  apply le_of_tendsto_of_tendsto' (fixed_tail K B M a hM) sup
  intro X
  apply share_le
  intro p pp he
  by_cases b : p≤B
  · exact Or.inr b
  · exact Or.inl (fun q hq r hr eq => he.2 (hits p pp (by omega) q hq r hr eq))

/-- One residue can supply all numerators at the same product t=q+1.
The divisor pair a,b can be used by each k when k*a*b divides q+1. -/
theorem simultaneous_ratio {K B p q a b : ℕ} (pr : p.Prime) (big : B<p)
    (qb : q+1≤B)
    (div : K.factorial*(a*b) ∣ q+1) (marked : q∣b*p+a) : Hit K B p := by
  refine ⟨q+1,mem_Icc.mpr ⟨by omega,qb⟩,?_⟩
  intro k hk
  obtain ⟨hk',hkK⟩ := mem_Icc.mp hk
  have kd := Nat.dvd_factorial (by omega : 0<k) hkK
  have both := (Nat.mul_dvd_mul kd (dvd_refl (a*b))).trans div
  obtain ⟨v,hv⟩ := both
  have idx : (q+1)/k = (a*b)*v := by
    rw [hv,mul_assoc,Nat.mul_div_cancel_left _ (by omega : 0<k)]
  have kp : k*((q+1)/k)=q+1 := by rw [idx]; simpa only [mul_assoc] using hv.symm
  have bound : k*((q+1)/k)-1=q := by omega
  have kdv : k ∣ q+1 := ⟨_,kp.symm⟩
  have jp : 0<(q+1)/k := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos q) kdv) (by omega)
  refine ⟨kdv,atMultiplier_of_divisor_ratio (a:=a) (b:=b) hk' pr jp (by omega) ?_ ?_ ?_⟩
  · rw [idx]; exact (dvd_mul_right a b).trans (dvd_mul_right ..)
  · rw [idx]; exact (dvd_mul_left b a).trans (dvd_mul_right ..)
  · rwa [bound]

#print axioms tail_le_product
#print axioms simultaneous_ratio

end ErdosStraus.PrimeMultiplierSieve
