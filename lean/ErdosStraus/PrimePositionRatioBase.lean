import ErdosStraus.PrimePositionOppositeBias
import ErdosStraus.PrimePositionCRTProduct

namespace ErdosStraus.PrimePositionRatioBase

open Finset Filter PrimeDensityDiagonal PrimePositionCRTProduct PrimePositionThreePowerTower
open PrimePositionOppositeBias
open scoped Topology

/-- The nonsquare ternary branch where the first denominator for 4/p is integral. -/
def Base (t p : ℕ) : Prop := p%3=2 ∧ 4∣p+gap t

/-- An observable event defined entirely by the two solution counts and the
admissibility of their first denominators. No valuation occurs in it. -/
def RatioAt (t q e p : ℕ) : Prop :=
  p%3=2 ∧ q*4∣p+gap t ∧
    let x := (p+gap t)/(q*4)
    0<discrepancy (q*4) p x ∧
    (2*(e:ℤ)+1)*discrepancy 4 p (q*x)=(2*(e:ℤ)+3)*discrepancy (q*4) p x

private theorem gap_mod_four (t : ℕ) : gap t%4=1 ∨ gap t%4=3 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show gap (t+1)=gap t*3 by simp [gap,pow_succ],Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

theorem base_fiber (t : ℕ) : Fiber 12 (Base t) (1/4) := by
  let a := if gap t%4=3 then 5 else 11
  have ha : a.Coprime 12 := by dsimp [a]; split <;> decide
  have h := and_class unrestricted (by decide : 0<12) (Nat.coprime_one_right 12) a ha
  simp only [one_mul,true_and,show Nat.totient 12=4 by decide,Nat.cast_ofNat] at h
  apply fiber_congr h
  intro p
  change p%12=a%12 ↔ p%3=2 ∧ 4∣p+gap t
  rcases gap_mod_four t with k|k <;> simp [a,k] <;> omega

theorem split_coprime {q : ℕ} (hq : q.Prime) (qc : q%3=1) : q.Coprime 12 := by
  apply hq.coprime_iff_not_dvd.mpr
  intro d
  have le := Nat.le_of_dvd (by decide : 0<12) d
  interval_cases q <;> norm_num at *

theorem gap_coprime_split {q : ℕ} (hq : q.Prime) (qc : q%3=1) (t : ℕ) :
    (gap t).Coprime q := by
  have c := (split_coprime hq qc).symm.coprime_dvd_left (by decide : 3∣12)
  exact c.pow_left _

theorem ratio_index_unique {a b : ℤ} {e f : ℕ} (pos : 0<b)
    (h : (2*(e:ℤ)+1)*a=(2*(e:ℤ)+3)*b) (h' : (2*(f:ℤ)+1)*a=(2*(f:ℤ)+3)*b) :
    e=f := by
  have id : 4*((e:ℤ)-f)*b=0 := by
    linear_combination (2*(f:ℤ)+1)*h - (2*(e:ℤ)+1)*h'
  rcases mul_eq_zero.mp ((mul_eq_zero.mp id).resolve_right pos.ne') with no|eq
  · norm_num at no
  · omega

/-- On the admissible class multiplication by 4q increases the q-valuation
by exactly one. -/
theorem exact_at_quotient {q t p x e : ℕ} (hq : q.Prime) (qc : q%3=1)
    (edge : q*4*x=p+gap t) :
    Exact q (e+1) (gap t) p ↔ x.factorization q=e := by
  have positive : 0<p+gap t := by unfold gap; positivity
  have hx : x≠0 := by intro z; simp [z] at edge; omega
  have no4 : ¬q∣4 := hq.coprime_iff_not_dvd.mp
    ((split_coprime hq qc).coprime_dvd_right (by decide : 4∣12))
  have f : (p+gap t).factorization q=1+x.factorization q := by
    rw [←edge,Nat.factorization_mul (Nat.mul_ne_zero hq.ne_zero (by decide)) hx,
      Nat.factorization_mul hq.ne_zero (by decide),Finsupp.add_apply,Finsupp.add_apply,
      hq.factorization_self,Nat.factorization_eq_zero_of_not_dvd no4,add_zero]
  unfold Exact
  rw [hq.pow_dvd_iff_le_factorization positive.ne',hq.pow_dvd_iff_le_factorization positive.ne',f]
  omega

#print axioms base_fiber
#print axioms split_coprime
#print axioms gap_coprime_split
#print axioms ratio_index_unique
#print axioms exact_at_quotient

end ErdosStraus.PrimePositionRatioBase
