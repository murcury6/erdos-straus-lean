import ErdosStraus.PrimePositionThreePowerDensity
import ErdosStraus.FourPrimeBothTypes

namespace ErdosStraus.PrimePositionOppositeBias

open Filter Finset PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionCounts
open PrimePositionThreeExact PrimePositionThreePowerTower PrimePositionThreePowerDensity
open FourPrimeBothTypes
open scoped Topology Classical

/-- Primes outside the class one modulo three contribute no bias factor. -/
theorem bias_mul {r x : ℕ} (hr : r≠0) (hx : x≠0)
    (inert : ∀ q∈r.primeFactors, q%3≠1) : threeBias (r*x)=threeBias x := by
  unfold threeBias
  rw [Nat.primeFactors_mul hr hx,eq_comm]
  apply prod_subset_one_on_sdiff (subset_union_right)
  · intro q hq
    obtain ⟨h,n⟩ := mem_sdiff.mp hq
    exact if_neg (inert q ((mem_union.mp h).resolve_right n))
  · intro q hq
    by_cases splitQ : q%3=1
    · have dv : ¬ q∣r := fun d => inert q
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,d,hr⟩) splitQ
      simp [splitQ,Nat.factorization_mul hr hx,Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd dv]
    · simp [splitQ]

/-- The discrepancy counts unordered Type II pairs twice. -/
noncomputable def discrepancy (k p x : ℕ) : ℤ :=
  2*(typeIICount k p x:ℤ)-(typeICount k p x:ℤ)

private def value (k p x : ℕ) : ℤ :=
  if p%3=1 then 0 else if k%3=1 then (threeBias x:ℤ) else -(threeBias x:ℤ)

private def miss (t k p : ℕ) : Prop := p.Prime ∧ ∃ x, gap t<p ∧ k*x=p+gap t ∧
  (3:ℤ)^t*discrepancy k p x ≠ value k p x

/-- Both equations have the same prime denominator. Their admissible first
denominators are r*x and x respectively, at the same gap. -/
def opposite (t k r p : ℕ) : Prop := ∀ x : ℕ, (r*k)*x=p+gap t →
  discrepancy k p (r*x) = -discrepancy (r*k) p x ∧
  (3:ℤ)^t*discrepancy k p (r*x) =
    (if p%3=1 then 0 else if k%3=1 then (threeBias x:ℤ) else -(threeBias x:ℤ))

/-- Multiplying the numerator by any r congruent to two modulo three
whose prime factors avoid one modulo three reverses the exact discrepancy
at the same gap, outside a set of relative prime density zero. -/
theorem opposite_prime_density (t k r : ℕ) (hk : 2≤k) (kc : k%3≠0) (rc : r%3=2)
    (inert : ∀ q∈r.primeFactors, q%3≠1) :
    Tendsto (primeShare (fun p => p.Prime ∧ ¬opposite t k r p)) atTop (𝓝 0) := by
  have rp : 0<r := by omega
  have lr : 2≤r*k := hk.trans (Nat.le_mul_of_pos_left _ rp)
  have thin (v : ℕ) (hv : 2≤v) : Tendsto (primeShare (miss t v)) atTop (𝓝 0) :=
    prime_discrepancy t v hv
  apply zero_of_eventually_imp _ (union_zero (thin k hk) (thin (r*k) lr))
  filter_upwards [eventually_gt_atTop (gap t)] with p hl
  rintro ⟨pr,err⟩
  by_contra no
  apply err
  intro x edge
  have one : k*(r*x)=p+gap t := by rw [←edge]; ring
  have hx : x≠0 := by intro z; rw [z,mul_zero] at edge; omega
  have good (v y : ℕ) (he : v*y=p+gap t) (hm : ¬miss t v p) :
      (3:ℤ)^t*discrepancy v p y=value v p y := by
    by_contra fail
    exact hm ⟨pr,y,hl,he,fail⟩
  obtain ⟨n1,n2⟩ := not_or.mp no
  have a := good k (r*x) one n1
  have b := good (r*k) x edge n2
  unfold value at a b
  rw [bias_mul rp.ne' hx inert] at a
  refine ⟨?_,a⟩
  have prod : (3:ℤ)^t*(discrepancy k p (r*x)+discrepancy (r*k) p x)=0 := by
    rw [mul_add,a,b,Nat.mul_mod r k 3,rc]
    rcases (show k%3=1 ∨ k%3=2 by omega) with h|h <;>
      by_cases g : p%3=1 <;> norm_num [h,g]
  have positive : (0:ℤ)<3^t := by positivity
  have z := (mul_eq_zero.mp prod).resolve_left positive.ne'
  omega

private theorem gap_mod_eight (t : ℕ) : gap t%8=1 ∨ gap t%8=3 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show gap (t+1)=gap t*3 by simp [gap,pow_succ],Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

private def residue (t : ℕ) : ℕ := if gap t%8=3 then 5 else 23

private theorem row (p t : ℕ) : p%24=residue t ↔ p%3=2 ∧ 8∣p+gap t := by
  rcases gap_mod_eight t with h|h <;> simp [residue,h] <;> omega

/-- The nonzero discrepancy reverses sign at the two first denominators,
and each of the four solution counts meets the given multiplicity bound. -/
def paired (t : ℕ) (e : ℝ) (p : ℕ) : Prop :=
  p%3=2 ∧ 8∣p+gap t ∧
    let x := (p+gap t)/8
    0<discrepancy 4 p (2*x) ∧ discrepancy 4 p (2*x) = -discrepancy 8 p x ∧
      BothTypes 4 p (2*x) ((Real.log p)^e) ∧ BothTypes 8 p x ((Real.log p)^e)

/-- At every fixed three-power gap an eighth of all primes carry
opposite nonzero discrepancies for 4/p and 8/p, together with
polylogarithmic multiplicity in each type in both equations. -/
theorem opposite_eighth (t : ℕ) : ∃ e : ℝ, 0<e ∧
    Tendsto (primeShare (paired t e)) atTop (𝓝 (1/8)) := by
  let J := gap t+1
  obtain ⟨e,he,rich⟩ := fixed_window_both_types_density_one 8 J
  let E (p : ℕ) := ∃ k j : ℕ, 2≤k ∧ k≤8 ∧ 0<j ∧ j≤J ∧
    ¬BothTypes k p (p/k+j) ((Real.log p)^e)
  have thin : Tendsto (primeShare E) atTop (𝓝 0) := rich
  have flip := opposite_prime_density t 4 2 (by decide) (by decide) (by decide)
    (by intro q h; have d := Nat.dvd_of_mem_primeFactors h
        have eq := (Nat.dvd_prime Nat.prime_two).mp d
        have := (Nat.prime_of_mem_primeFactors h).two_le
        omega)
  let c := residue t
  have unit : c<24 ∧ c.Coprime 24 := by dsimp [c,residue]; split <;> decide
  have residues := classes (q:=24) (by decide) {c} (fun a ha => (mem_singleton.mp ha).symm ▸ unit)
  have base : Tendsto (primeShare (fun p => p%24=c)) atTop (𝓝 (1/8)) := by
    simpa [show Nat.totient 24=8 by decide] using residues
  refine ⟨e,he,transfer base (union_zero flip thin) ?_⟩
  intro p pp ok
  obtain ⟨hopp,hfull⟩ := not_or.mp ok
  have opp : opposite t 4 2 p := by by_contra n; exact hopp ⟨pp,n⟩
  rw [show p%24=c ↔ _ from row p t]
  refine ⟨fun H => ⟨H.1,H.2.1⟩,?_⟩
  rintro ⟨cl,dv⟩
  set x := (p+gap t)/8
  have eq : 8*x=p+gap t := Nat.mul_div_cancel' dv
  have eq4 : 4*(2*x)=p+gap t := by omega
  obtain ⟨same,mag⟩ := opp x eq
  have gp : 0<gap t := by unfold gap; positivity
  have bpos : 0<threeBias x := by apply prod_pos; intro q _; split <;> omega
  simp [cl] at mag
  have pos : 0<discrepancy 4 p (2*x) := by
    by_contra! h
    have z := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)≤3^t by positivity) h
    omega
  refine ⟨cl,dv,pos,same,?_,?_⟩
  · have repl : p/4+(2*x-p/4)=2*x := by omega
    by_contra fail
    exact hfull ⟨4,2*x-p/4,by decide,by decide,by omega,by dsimp [J]; omega,by rw [repl]; exact fail⟩
  · have repl : p/8+(x-p/8)=x := by omega
    by_contra fail
    exact hfull ⟨8,x-p/8,by decide,by decide,by omega,by dsimp [J]; omega,by rw [repl]; exact fail⟩

#print axioms bias_mul
#print axioms opposite_prime_density
#print axioms opposite_eighth

end ErdosStraus.PrimePositionOppositeBias
