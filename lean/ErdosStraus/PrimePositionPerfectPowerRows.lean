import ErdosStraus.PrimePositionBiasProgression
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace ErdosStraus.PrimePositionPerfectPowerRows

open Filter Finset Polynomial PrimeDensityDiagonal PrimePositionResidueDensity
open PrimePositionBiasTransfer PrimePositionBiasCylinder PrimePositionBiasProgression
open PrimePositionOppositeBias PrimePositionThreePowerTower PrimePositionThreeExact
open scoped Topology Classical

/-- Squarefree products of d distinct primes congruent to one modulo three. -/
def Shape (r d : ℕ) : Prop := r%3=1 ∧ r.primeFactors.card=d ∧
  ∀ q∈r.primeFactors,q%3=1 ∧ r.factorization q=1

theorem shape_exists (d : ℕ) : ∃ r : ℕ, Shape r d := by
  induction d with
  | zero => exact ⟨1,by simp [Shape]⟩
  | succ d ih =>
    obtain ⟨r,rc,card,old⟩ := ih
    obtain ⟨q,big,hq,cls⟩ := Nat.forall_exists_prime_gt_and_eq_mod (isUnit_one (M:=ZMod 3)) r
    have qc : q%3=1 := (ZMod.natCast_eq_natCast_iff' q 1 3).mp cls
    have rp : 0<r := by omega
    have nd : ¬q∣r := fun h => big.not_ge (Nat.le_of_dvd rp h)
    have newq : q∉r.primeFactors := fun h => nd (Nat.dvd_of_mem_primeFactors h)
    have factors : (q*r).primeFactors=insert q r.primeFactors := by
      simp [Nat.primeFactors_mul hq.ne_zero rp.ne',hq]
    refine ⟨q*r,by simp [Nat.mul_mod q r 3,qc,rc],by simp [factors,newq,card],?_⟩
    intro a ha
    rw [factors,mem_insert] at ha
    rw [Nat.factorization_mul hq.ne_zero rp.ne',Finsupp.add_apply]
    rcases ha with rfl|mem
    · simp [qc,hq.factorization_self,Nat.factorization_eq_zero_of_not_dvd nd]
    · have ne : a≠q := fun h => newq (h ▸ mem)
      have no : ¬a∣q := fun ha => ne
        ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors mem) hq).mp ha)
      simp [Nat.factorization_eq_zero_of_not_dvd no,old a mem]

private theorem support_shape {r d : ℕ} (shape : Shape r d) : splitSupport r=r.primeFactors :=
  Finset.filter_true_of_mem (fun q h => (shape.2.2 q h).1)

private theorem peak_shape {r d : ℕ} (shape : Shape r d) : peak r=3^d := by
  rw [peak,localProduct,support_shape shape,←shape.2.1]
  calc (∏ q∈r.primeFactors, (2*r.factorization q+1)) = ∏ _ ∈ r.primeFactors,3 := by
         exact prod_congr rfl (fun q h => by simp [(shape.2.2 q h).2])
       _ = _ := by simp

private theorem normalized {r d x : ℕ} (shape : Shape r d)
    (free : ∀ q∈splitSupport r,x.factorization q=0) :
    weight r x=1 ∧ ∀ i : ℕ, (towerPolynomial r x).eval (i:ℤ)=(2*(i:ℤ)+1)^d := by
  have clear (q : ℕ) (h : q∈r.primeFactors) := free q (support_shape shape ▸ h)
  constructor
  · rw [weight_eq]
    exact prod_eq_one (fun q h => by simp [clear q h])
  · intro i
    rw [towerPolynomial,eval_prod,support_shape shape,←shape.2.1]
    calc (∏ q∈r.primeFactors, _) = ∏ _∈r.primeFactors,(2*(i:ℤ)+1) := by
           apply prod_congr rfl
           intro q h
           change (C (2*(r.factorization q:ℤ))*X+C (2*(x.factorization q:ℤ)+1)).eval (i:ℤ)=_
           simp [(shape.2.2 q h).2,clear q h]
         _ = _ := by simp

private theorem class_four {r d : ℕ} (shape : Shape r d) (n : ℕ) : (4*r^n)%3=1 := by
  rw [Nat.mul_mod,Nat.pow_mod]
  simp [shape.1]

/-- The actual discrepancies along a complete admissible row are
positive odd d-th powers times the discrepancy at the top numerator. -/
def powerRows (t r d N p : ℕ) : Prop := p%3=2 ∧ ∃ x : ℕ, (4*r^N)*x=p+gap t ∧
  0<discrepancy (4*r^N) p x ∧ ∀ i≤N, discrepancy (4*r^(N-i)) p (r^i*x) =
    (2*(i:ℤ)+1)^d*discrepancy (4*r^N) p x

private theorem realized {t r d N p : ℕ} (shape : Shape r d) (law : towerLaw t 4 r N p)
    (ad : cylinder t (4*r^N) (splitSupport r) (fun _=>0) p) : powerRows t r d N p := by
  obtain ⟨pc,x,edge,free⟩ := ad
  obtain ⟨w,poly⟩ := normalized shape free
  have values (i : ℕ) (hi : i≤N) := law x edge i hi
  have v (i : ℕ) (hi : i≤N) :
      (3:ℤ)^t*discrepancy (4*r^(N-i)) p (r^i*x)=(threeBias x:ℤ)*(2*(i:ℤ)+1)^d := by
    simpa [orientation,orientedCount,pc,class_four shape,w,poly] using values i hi
  have v0 : (3:ℤ)^t * discrepancy (4*r^N) p x=threeBias x := by simpa using v 0 (by omega)
  have bp : 0<threeBias x := by apply prod_pos; intro q _; split <;> omega
  have tp : (0:ℤ)<3^t := by positivity
  refine ⟨pc,x,edge,?_,?_⟩
  · by_contra! bad
    have z := mul_nonpos_of_nonneg_of_nonpos tp.le bad
    omega
  · intro i hi
    apply mul_left_cancel₀ tp.ne'
    rw [v i hi,←v0]
    ring

/-- No density exceptions at gap 3 on the congruence-defined family,
at every row length and every prime above three. -/
theorem gap_three_realization {r d N p : ℕ} (shape : Shape r d) (hp : p.Prime) (big : 3<p)
    (ad : cylinder 0 (4*r^N) (splitSupport r) (fun _=>0) p) : powerRows 0 r d N p :=
  realized shape (gap_three_tower (by decide) (by have := shape.1; omega) hp big) ad

private theorem monotone_share {P Q : ℕ→Prop} (inc : ∀ p, P p → Q p) (X : ℕ) :
    primeShare P X ≤ primeShare Q X := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1)
  rintro p ⟨hx,hp,h⟩
  exact ⟨hx,hp,inc p h⟩

/-- The entire perfect-power row has a positive, explicit limiting density.
Its first ratio is already maximal, so the probability is exact for the
observed counts with no restrictions on valuations in the event. -/
theorem power_rows_density {r d : ℕ} (shape : Shape r d) (t N : ℕ) (en : 0<N) :
    Tendsto (primeShare (powerRows t r d N)) atTop
      (𝓝 ((1/(2*((4*r^N).totient:ℝ)))*∏ q∈splitSupport r,(1-1/(q:ℝ)))) := by
  have rc := shape.1
  have rp : 0<r := by omega
  have sub : splitSupport r⊆(4*r^N).primeFactors := by
    rw [Nat.primeFactors_mul (by decide : 4≠0) (pow_ne_zero _ rp.ne'),Nat.primeFactors_pow _ en.ne']
    exact fun q h => mem_union_right _ (mem_filter.mp h).1
  have raw := cylinder_density t (4*r^N) (by rw [class_four shape]; decide) _ sub (fun _=>0)
  simp only [geometric,pow_zero,div_one] at raw
  let A := cylinder t (4*r^N) (splitSupport r) (fun _=>0)
  have lower := PrimePositionResidueDensity.transfer (P:=fun p => A p ∧ (p.Prime → towerLaw t 4 r N p))
    raw (tower_density_zero t 4 r N (by decide) rp)
    (fun p hp good => by
      have all : towerLaw t 4 r N p := by by_contra bad; exact good ⟨hp,bad⟩
      simp [A,all])
  let n := 4*r^(N-1)
  have mul : r*n = 4*r^N := by
    dsimp [n]
    calc r*(4*r^(N-1)) = 4*(r^(N-1)*r) := by ring
         _ = _ := by rw [←pow_succ,Nat.sub_add_cancel en]
  have hn : 2≤n := le_trans (by decide : 2≤4) (Nat.le_mul_of_pos_right _ (pow_pos rp _))
  have upper := peak_density t n r hn (by rw [show n%3=1 from class_four shape _]; decide) (by omega)
  rw [mul] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · apply Eventually.of_forall
    intro X
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1)
    rintro p ⟨hx,hp,hA,all⟩
    exact ⟨hx,hp,realized shape (all hp) hA⟩
  · apply Eventually.of_forall
    intro X
    apply monotone_share
    rintro p ⟨pc,x,edge,pos,rows⟩
    refine ⟨pc,x,mul ▸ edge,mul ▸ pos.ne',?_⟩
    simpa only [mul,rc,if_true,one_mul,peak_shape shape,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_one,one_mul,pow_one,show (2:ℤ)*1+1=3 by decide] using rows 1 en

/-- Cancellation of the Euler factors gives a single reciprocal integer
for the probability of the whole row. -/
theorem power_rows_exact_density {r d : ℕ} (shape : Shape r d) (t N : ℕ) (en : 0<N) :
    Tendsto (primeShare (powerRows t r d N)) atTop (𝓝 (1/(4*(r:ℝ)^N))) := by
  have raw := power_rows_density shape t N en
  rw [support_shape shape] at raw
  let A : ℝ := ∏ q∈r.primeFactors,(1-1/(q:ℝ))
  have pos : 0<A := by
    apply prod_pos
    intro q h
    have qp := Nat.prime_of_mem_primeFactors h
    apply sub_pos.mpr
    apply (div_lt_iff₀ (show (0:ℝ)<q by exact_mod_cast qp.pos)).mpr
    simpa using (show (1:ℝ)<q by exact_mod_cast qp.one_lt)
  have rp : 0<r := by have := shape.1; omega
  have c2 : (2:ℕ).Coprime r := Nat.prime_two.coprime_iff_not_dvd.mpr fun bad => by
    have h := (shape.2.2 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,bad,rp.ne'⟩)).1
    omega
  have c4 : (4:ℕ).Coprime (r^N) := (c2.pow_left 2).pow_right _
  have z : ((r^N).totient : ℝ)=(r:ℝ)^N*A := by
    have h := congrArg (fun a : ℚ => (a:ℝ)) (Nat.totient_eq_mul_prod_factors (r^N))
    push_cast at h
    simpa [A,one_div,Nat.primeFactors_pow r en.ne'] using h
  change Tendsto _ _ (𝓝 (1/(2*((4*r^N).totient:ℝ))*A)) at raw
  have big : (r:ℝ)≠0 := by exact_mod_cast rp.ne'
  have val : 1/(2*((4*r^N).totient:ℝ))*A=1/(4*(r:ℝ)^N) := by
    rw [Nat.totient_mul c4,Nat.cast_mul,show Nat.totient 4=2 by decide,z]
    field_simp [big,pos.ne']
    <;> ring
  rwa [val] at raw

#print axioms shape_exists
#print axioms gap_three_realization
#print axioms power_rows_density
#print axioms power_rows_exact_density

end ErdosStraus.PrimePositionPerfectPowerRows
