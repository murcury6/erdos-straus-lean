import ErdosStraus.PrimePositionBiasTransfer
import ErdosStraus.PrimePositionCRTProduct

namespace ErdosStraus.PrimePositionBiasCylinder

open Finset Filter PrimeDensityDiagonal PrimePositionCRTProduct PrimePositionResidueDensity
open PrimePositionBiasTransfer PrimePositionOppositeBias PrimePositionThreePowerTower
open scoped Topology Classical

/-- Geometric mass on the nonnegative valuations of an admissible first denominator. -/
noncomputable def geometric (q e : ℕ) : ℝ := (1-1/(q:ℝ))/(q:ℝ)^e

private def test (h n : ℕ) (S : Finset ℕ) (v : ℕ→ℕ) (q p : ℕ) : Prop :=
  if q∈S then Exact q (n.factorization q+v q) h p else q^(n.factorization q)∣p+h

private noncomputable def mass (n : ℕ) (S : Finset ℕ) (v : ℕ→ℕ) (q : ℕ) : ℝ :=
  (1/((q^(n.factorization q)).totient:ℝ))*(if q∈S then geometric q (v q) else 1)

private theorem weight_eq {q e : ℕ} (hq : q.Prime) (he : 0<e) (v : ℕ) :
    (1/((q^e).totient:ℝ))*geometric q v=1/(q:ℝ)^(e+v) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have q1 : 1≤q := hq.one_lt.le
  rw [Nat.totient_prime_pow_succ hq,geometric,Nat.cast_mul,Nat.cast_sub q1,Nat.cast_one,
    Nat.cast_pow,pow_add,pow_succ]
  have q0 : (q:ℝ)≠0 := by exact_mod_cast hq.ne_zero
  have q2 : (q:ℝ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast hq.one_lt.ne')
  field_simp

private theorem product_fiber (h n : ℕ) (S : Finset ℕ) (v : ℕ→ℕ)
    (T : Finset ℕ) (sub : T⊆n.primeFactors) (hcop : h.Coprime n) :
    Fiber (∏ q∈T,q) (fun p => ∀ q∈T,test h n S v q p) (∏ q∈T,mass n S v q) := by
  induction T using Finset.induction_on with
  | empty => simpa using unrestricted
  | @insert q T nq ih =>
    obtain ⟨hq,div,nz⟩ := Nat.mem_primeFactors.mp (sub (mem_insert_self q T))
    have H := ih (fun _ h => sub (mem_insert_of_mem h))
    have prime (r : ℕ) (hr : r∈T) := Nat.prime_of_mem_primeFactors (sub (mem_insert_of_mem hr))
    have co : q.Coprime (∏ r∈T,r) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      apply hq.coprime_iff_not_dvd.mpr
      intro d
      exact nq (((Nat.prime_dvd_prime_iff_eq hq (prime r hr)).mp d) ▸ hr)
    have hh : h.Coprime q := hcop.coprime_dvd_right div
    have pos := (hq.dvd_iff_one_le_factorization nz).mp div
    rw [prod_insert nq,prod_insert nq,mul_comm q,mul_comm (mass n S v q)]
    by_cases inS : q∈S
    · have E := exact_factor H hq co hh (show 0<n.factorization q+v q by omega)
      rw [mass,if_pos inS,weight_eq hq pos,mul_one_div]
      apply fiber_congr E
      intro p
      simp [test,inS,and_comm]
    · have E := divisible H hq co hh (n.factorization q)
      rw [mass,if_neg inS,mul_one,mul_one_div]
      apply fiber_congr E
      intro p
      simp [test,inS,and_comm]

private theorem product_mass {n : ℕ} (hn : n≠0) (S : Finset ℕ) (sub : S⊆n.primeFactors)
    (v : ℕ→ℕ) : (∏ q∈n.primeFactors,mass n S v q)=
      (1/(n.totient:ℝ))*∏ q∈S,geometric q (v q) := by
  simp only [mass,prod_mul_distrib]
  congr 1
  · rw [prod_div_distrib,prod_const_one]
    congr 1
    have e := Nat.multiplicative_factorization Nat.totient (@Nat.totient_mul) Nat.totient_one hn
    simpa [Finsupp.prod,Nat.support_factorization] using congrArg (fun a : ℕ => (a:ℝ)) e.symm
  · symm
    apply prod_subset_one_on_sdiff sub
    · intro q h
      simp [(mem_sdiff.mp h).2]
    · intro q h
      simp [h]

/-- Specifying valuations at any subset of the numerator's prime factors.
Conditional on the admissible 3-power gap and p=2 mod 3, these valuations
are independent and have mass (1-1/q)/q^v at each coordinate. -/
def cylinder (t n : ℕ) (S : Finset ℕ) (v : ℕ→ℕ) (p : ℕ) : Prop :=
  p%3=2 ∧ ∃ x : ℕ, n*x=p+gap t ∧ ∀ q∈S,x.factorization q=v q

theorem cylinder_density (t n : ℕ) (nc : n%3≠0) (S : Finset ℕ) (sub : S⊆n.primeFactors)
    (v : ℕ→ℕ) : Tendsto (primeShare (cylinder t n S v)) atTop
      (𝓝 ((1/(2*(n.totient:ℝ)))*∏ q∈S,geometric q (v q))) := by
  have np : 0<n := by omega
  have c3 := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3∣n by omega)
  have hc : (gap t).Coprime n := c3.pow_left _
  have H := product_fiber (gap t) n S v n.primeFactors (fun _ h => h) hc
  have cs : (3:ℕ).Coprime (∏ q∈n.primeFactors,q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q h
    exact c3.coprime_dvd_right (Nat.dvd_of_mem_primeFactors h)
  have raw := H 3 2 (by decide) cs (by decide)
  rw [product_mass np.ne' S sub v,show Nat.totient 3=2 by decide] at raw
  have target : ((1/(n.totient:ℝ))*(∏ q∈S,geometric q (v q)))/(2:ℕ) =
      (1/(2*(n.totient:ℝ)))*∏ q∈S,geometric q (v q) := by push_cast; ring
  rw [target] at raw
  apply raw.congr
  intro X
  apply congrArg (fun P => primeShare P X)
  funext p
  apply propext
  change ((∀ q∈n.primeFactors,test (gap t) n S v q p) ∧ p%3=2) ↔ _
  have hp : 0<p+gap t := by
    have : 0<gap t := by unfold gap; positivity
    omega
  have exact_iff (q : ℕ) (hq : q.Prime) (e : ℕ) :
      Exact q e (gap t) p ↔ (p+gap t).factorization q=e := by
    rw [Exact,hq.pow_dvd_iff_le_factorization hp.ne',hq.pow_dvd_iff_le_factorization hp.ne']
    omega
  constructor
  · rintro ⟨all,cls⟩
    have div : n∣p+gap t := by
      apply (Nat.factorization_le_iff_dvd np.ne' hp.ne').mp
      intro q
      by_cases mem : q∈n.primeFactors
      · have h := all q mem
        have qp := Nat.prime_of_mem_primeFactors mem
        by_cases yes : q∈S
        · rw [test,if_pos yes,exact_iff _ qp] at h
          omega
        · rw [test,if_neg yes,qp.pow_dvd_iff_le_factorization hp.ne'] at h
          exact h
      · have z : n.factorization q=0 := by
          simpa only [←Nat.support_factorization,Finsupp.notMem_support_iff] using mem
        rw [z]
        exact Nat.zero_le _
    obtain ⟨x,eq⟩ := div
    have hx : x≠0 := by intro z; simp [z] at eq; omega
    refine ⟨cls,x,eq.symm,?_⟩
    intro q hq
    have m := sub hq
    have h := all q m
    rw [test,if_pos hq,exact_iff _ (Nat.prime_of_mem_primeFactors m),eq,
      Nat.factorization_mul np.ne' hx,Finsupp.add_apply] at h
    omega
  · rintro ⟨cls,x,edge,profile⟩
    have hx : x≠0 := by intro z; simp [z] at edge; omega
    refine ⟨?_,cls⟩
    intro q hq
    have qp := Nat.prime_of_mem_primeFactors hq
    by_cases yes : q∈S
    · rw [test,if_pos yes,exact_iff _ qp,←edge,Nat.factorization_mul np.ne' hx,Finsupp.add_apply,profile q yes]
    · rw [test,if_neg yes,qp.pow_dvd_iff_le_factorization hp.ne',←edge,
        Nat.factorization_mul np.ne' hx,Finsupp.add_apply]
      omega

/-- The split primes of the numerator multiplier are precisely the
coordinates that affect the magnitude of the discrepancy ratio. -/
def splitSupport (r : ℕ) : Finset ℕ := r.primeFactors.filter fun q => q%3=1

def localProduct (r : ℕ) (v : ℕ→ℕ) := ∏ q∈splitSupport r, (2*v q+1)

private theorem weight_product (r x : ℕ) :
    PrimePositionBiasTransfer.weight r x = localProduct r (x.factorization ·) := by
  simp [PrimePositionBiasTransfer.weight_eq,localProduct,splitSupport,prod_filter]

/-- Valuation profile and exact nonzero transfer ratio on the same prime. -/
def ratioCell (t k r : ℕ) (v : ℕ→ℕ) (p : ℕ) : Prop :=
  p%3=2 ∧ ∃ x : ℕ, (r*k)*x=p+gap t ∧ (∀ q∈splitSupport r,x.factorization q=v q) ∧
    discrepancy (r*k) p x ≠ 0 ∧
    (localProduct r v:ℤ)*discrepancy k p (r*x) =
      (if r%3=1 then (1:ℤ) else -1)*
        (localProduct r (fun q => r.factorization q+v q):ℤ)*discrepancy (r*k) p x

/-- At a fixed three-power gap and arbitrary admissible numerator
multiplier, the exact signed ratio and a prescribed vector of valuations
have the full product probability of that vector. -/
theorem ratio_cell_density (t k r : ℕ) (hk : 2≤k) (kc : k%3≠0) (rc : r%3≠0)
    (v : ℕ→ℕ) : Tendsto (primeShare (ratioCell t k r v)) atTop
      (𝓝 ((1/(2*((r*k).totient:ℝ)))*∏ q∈splitSupport r,geometric q (v q))) := by
  have nz : (r*k)%3≠0 := by
    rw [Nat.mul_mod]
    rcases (show r%3=1 ∨ r%3=2 by omega) with a|a <;>
      rcases (show k%3=1 ∨ k%3=2 by omega) with b|b <;> simp [a,b]
  have rp : 0<r := by omega
  have rk := hk.trans (Nat.le_mul_of_pos_left k rp)
  have sub : splitSupport r ⊆ (r*k).primeFactors := by
    rw [Nat.primeFactors_mul rp.ne' (by omega : k≠0)]
    exact fun q h => mem_union_left _ (mem_filter.mp h).1
  have law := cylinder_density t (r*k) nz (splitSupport r) sub v
  apply transfer law (union_zero (transfer_density_zero t k r hk kc rc) (nonzero_density_zero t (r*k) rk))
  intro p hp good
  obtain ⟨tr,no⟩ := not_or.mp good
  constructor
  · rintro ⟨cp,x,edge,vals,_⟩
    exact ⟨cp,x,edge,vals⟩
  · rintro ⟨cp,x,edge,vals⟩
    have hx : x≠0 := by
      intro z
      have gp : 0<gap t := by unfold gap; positivity
      simp [z] at edge
      omega
    have yes : transferLaw t k r p := by by_contra fail; exact tr ⟨hp,fail⟩
    have eq := yes x edge
    have w0 : PrimePositionBiasTransfer.weight r x=localProduct r v := by
      rw [weight_product]
      exact prod_congr rfl (fun q h => by simp [vals q h])
    have w1 : PrimePositionBiasTransfer.weight r (r*x)=
        localProduct r (fun q => r.factorization q+v q) := by
      rw [weight_product]
      exact prod_congr rfl (fun q h => by simp [Nat.factorization_mul rp.ne' hx,Finsupp.add_apply,vals q h])
    refine ⟨cp,x,edge,vals,fun z => no ⟨hp,cp,x,edge,z⟩,?_⟩
    rw [w0,w1] at eq
    by_cases pos : r%3=1 <;> simpa [pos] using eq

/-- Largest possible absolute ratio on the set where the transfer law holds. -/
def peak (r : ℕ) := localProduct r (r.factorization ·)

private theorem peak_iff {r x : ℕ} (hr : r≠0) (hx : x≠0) :
    PrimePositionBiasTransfer.weight r (r*x)=peak r*PrimePositionBiasTransfer.weight r x ↔
      ∀ q∈splitSupport r,x.factorization q=0 := by
  simp only [weight_product,peak,localProduct,Nat.factorization_mul hr hx,Finsupp.add_apply,
    ←prod_mul_distrib]
  constructor
  · intro eq q mem
    by_contra nz
    have a := Nat.dvd_of_mem_primeFactors (mem_filter.mp mem).1
    have qp := Nat.prime_of_mem_primeFactors (mem_filter.mp mem).1
    have rp := (qp.dvd_iff_one_le_factorization hr).mp a
    apply (ne_of_lt (Finset.prod_lt_prod (fun i (hi : i∈splitSupport r) =>
      show 0<2*(r.factorization i+x.factorization i)+1 by omega)
      (fun i _ => show 2*(r.factorization i+x.factorization i)+1 ≤
        (2*r.factorization i+1)*(2*x.factorization i+1) by nlinarith)
      ⟨q,mem,by
        have pos := Nat.mul_pos rp (show 0<x.factorization q by omega)
        nlinarith⟩)) eq
  · intro zero
    apply prod_congr rfl
    intro q mem
    simp [zero q mem]

/-- The actual nonzero signed discrepancy ratio attains its peak. -/
def atPeak (t k r p : ℕ) : Prop :=
  p%3=2 ∧ ∃ x : ℕ, (r*k)*x=p+gap t ∧ discrepancy (r*k) p x≠0 ∧
    discrepancy k p (r*x)=(if r%3=1 then (1:ℤ) else -1)*(peak r:ℤ)*discrepancy (r*k) p x

/-- The full peak-ratio event, with no valuation conditions in its
definition, has conditional probability the product of (1-1/q). -/
theorem peak_density (t k r : ℕ) (hk : 2≤k) (kc : k%3≠0) (rc : r%3≠0) :
    Tendsto (primeShare (atPeak t k r)) atTop
      (𝓝 ((1/(2*((r*k).totient:ℝ)))*∏ q∈splitSupport r,(1-1/(q:ℝ)))) := by
  have raw := ratio_cell_density t k r hk kc rc (fun _=>0)
  simp only [geometric,pow_zero,div_one] at raw
  apply transfer raw (transfer_density_zero t k r hk kc rc)
  intro p hp good
  have law : transferLaw t k r p := by by_contra fail; exact good ⟨hp,fail⟩
  have one : localProduct r (fun _=>0)=1 := by simp [localProduct]
  have top : localProduct r (fun q=>r.factorization q+0)=peak r := by simp [peak]
  constructor
  · rintro ⟨pc,x,edge,dnz,peakEq⟩
    have hx : x≠0 := by
      intro z
      have gp : 0<gap t := by unfold gap; positivity
      simp [z] at edge
      omega
    have same := law x edge
    rw [peakEq] at same
    have van : ((PrimePositionBiasTransfer.weight r x:ℤ)*(peak r) -
        (PrimePositionBiasTransfer.weight r (r*x):ℤ))*discrepancy (r*k) p x=0 := by
      by_cases pos : r%3=1
      · simp [pos] at same
        linear_combination same
      · simp [pos] at same
        linear_combination same
    have val := sub_eq_zero.mp ((mul_eq_zero.mp van).resolve_right dnz)
    have eq' : PrimePositionBiasTransfer.weight r (r*x)=peak r * PrimePositionBiasTransfer.weight r x := by
      rw [mul_comm (peak r) (PrimePositionBiasTransfer.weight r x)]
      exact_mod_cast val.symm
    refine ⟨pc,x,edge,(peak_iff (by omega : r≠0) hx).mp eq',dnz,?_⟩
    simpa only [one,top,Nat.cast_one,one_mul] using peakEq
  · rintro ⟨pc,x,edge,_,dnz,ratio⟩
    exact ⟨pc,x,edge,dnz,by simpa only [one,top,Nat.cast_one,one_mul] using ratio⟩

#print axioms cylinder_density
#print axioms ratio_cell_density
#print axioms peak_density

end ErdosStraus.PrimePositionBiasCylinder
