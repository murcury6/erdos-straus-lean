import ErdosStraus.PrimePositionInverseDensity
import ErdosStraus.PrimePositionElevenBridge

namespace ErdosStraus.PrimePositionRayMass

open Finset Filter PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionBiasCylinder
open PrimePositionInverseDensity PrimePositionThreePowerTower
open scoped Topology Classical

def ray (t r N : ℕ) (a b : ℕ→ℕ) (p : ℕ) : Prop :=
  ∃ m : ℕ, cylinder t (4*r^N) (splitSupport r) (fun q => a q+b q*m) p

private def truncated (A : ℕ→ℕ→Prop) (K p : ℕ) : Prop := ∃ m<K,A m p

private theorem prefix_density {A : ℕ→ℕ→Prop} {d : ℕ→ℝ}
    (ha : ∀ m,Tendsto (primeShare (A m)) atTop (𝓝 (d m)))
    (disj : ∀ m k p,A m p → A k p → m=k) (K : ℕ) :
    Tendsto (primeShare (truncated A K)) atTop (𝓝 (∑ m∈range K,d m)) := by
  induction K with
  | zero =>
    have h : primeShare (truncated A 0)=(fun _=>0) := by funext X; simp [primeShare,truncated]
    rw [h,sum_range_zero]
    exact tendsto_const_nhds
  | succ K ih =>
    have eq : truncated A (K+1)=(fun p => truncated A K p ∨ A K p) := by
      funext p
      apply propext
      constructor
      · rintro ⟨m,hm,h⟩
        rcases Nat.lt_or_eq_of_le (show m≤K by omega) with lt|rfl
        · exact Or.inl ⟨m,lt,h⟩
        · exact Or.inr h
      · rintro (⟨m,hm,h⟩|h)
        · exact ⟨m,by omega,h⟩
        · exact ⟨K,by omega,h⟩
    rw [eq,Finset.sum_range_succ]
    apply PrimePositionElevenBridge.add_disjoint ih (ha K)
    rintro p ⟨m,hm,h⟩ hk
    exact hm.ne (disj m K p h hk)

private theorem share_compare {P Q E : ℕ→Prop} (inc : ∀ p,P p → Q p ∨ E p) (X : ℕ) :
    primeShare P X≤primeShare Q X+primeShare E X := by
  classical
  have mass (S : ℕ→Prop) : primeShare S X=((sample S X).card:ℝ)/(((range X).filter Nat.Prime).card:ℝ) := by
    have h : {p : ℕ | p<X ∧ p.Prime ∧ S p}=↑(sample S X) := by ext p; simp [sample]
    simp [primeShare,h]
  have sub : sample P X⊆sample Q X ∪ sample E X := by
    intro p hp
    obtain ⟨hx,pr,h⟩ := mem_filter.mp hp
    rcases inc p h with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,pr,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,pr,h⟩)
  rw [mass,mass,mass,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_le_card sub).trans (card_union_le ..)

private theorem infinite_union {A E : ℕ→ℕ→Prop} {d e : ℕ→ℝ} {L : ℝ}
    (ha : ∀ m,Tendsto (primeShare (A m)) atTop (𝓝 (d m)))
    (disj : ∀ m k p,A m p → A k p → m=k)
    (hd : Tendsto (fun K=> ∑ m∈range K,d m) atTop (𝓝 L))
    (he : ∀ K,Tendsto (primeShare (E K)) atTop (𝓝 (e K)))
    (hz : Tendsto e atTop (𝓝 0))
    (tail : ∀ K m p,K≤m → A m p → E K p) :
    Tendsto (primeShare (fun p => ∃ m,A m p)) atTop (𝓝 L) := by
  have fzero (X : ℕ) : primeShare (fun _=>False) X=0 := by simp [primeShare]
  apply tendsto_order.mpr
  constructor
  · intro a al
    obtain ⟨K,hK⟩ := ((tendsto_order.mp hd).1 a al).exists
    filter_upwards [(tendsto_order.mp (prefix_density ha disj K)).1 a hK] with X hX
    have le := share_compare (P := truncated A K) (Q := fun p => ∃ m,A m p) (E := fun _ => False)
      (fun _ ⟨m,_,h⟩ => Or.inl ⟨m,h⟩) X
    rw [fzero,add_zero] at le
    exact hX.trans_le le
  · intro a la
    have high := hd.add hz
    rw [add_zero] at high
    obtain ⟨K,hK⟩ := ((tendsto_order.mp high).2 a la).exists
    filter_upwards [(tendsto_order.mp ((prefix_density ha disj K).add (he K))).2 a hK] with X hX
    exact (share_compare (P := fun p => ∃ m,A m p) (Q := truncated A K) (E := E K) (fun p ⟨m,h⟩ =>
      if lt : m<K then Or.inl ⟨m,lt,h⟩ else Or.inr (tail K m p (by omega) h)) X).trans_lt hX

/-- Exact prime density of every increasing affine valuation ray. -/
theorem ray_density {r N : ℕ} (rc : r%3=1) (en : 0<N)
    (split : ∀ q∈r.primeFactors,q%3=1) (ne : (splitSupport r).Nonempty)
    (a b : ℕ→ℕ) (bp : ∀ q∈splitSupport r,0<b q) (t : ℕ) :
    Tendsto (primeShare (ray t r N a b)) atTop
      (𝓝 ((1/(4*(r:ℝ)^N*∏ q∈splitSupport r,(q:ℝ)^(a q))) /
        (1-1/(∏ q∈splitSupport r,(q:ℝ)^(b q))))) := by
  let S := splitSupport r
  let n := 4*r^N
  let C : ℝ := 1/(4*(r:ℝ)^N*∏ q∈S,(q:ℝ)^(a q))
  let B : ℝ := ∏ q∈S,(q:ℝ)^(b q)
  let A := fun m => cylinder t n S (fun q => a q+b q*m)
  have rp : 0<r := by omega
  have np : 0<n := by dsimp [n]; positivity
  have nc : n%3≠0 := by
    change (4*r^N)%3≠0
    rw [PrimePositionRowSamples.class_four rc]
    decide
  have sub : S⊆n.primeFactors := by
    dsimp [n]
    rw [Nat.primeFactors_mul (by decide : 4≠0) (pow_ne_zero _ rp.ne'),Nat.primeFactors_pow _ en.ne']
    exact fun q mem => mem_union_right _ (mem_filter.mp mem).1
  have prime (q : ℕ) (hq : q∈S) := Nat.prime_of_mem_primeFactors (sub hq)
  have bg : 1<B := by
    have v := Finset.prod_lt_prod_of_nonempty (f := fun _ : ℕ => (1:ℝ)) (g := fun q => (q:ℝ)^(b q))
      (fun _ _ => one_pos) (fun q h => one_lt_pow₀ (by exact_mod_cast (prime q h).one_lt) (bp q h).ne') ne
    simpa [B,S] using v
  have bpos : 0<B := by linarith
  have blt : 1/B<1 := (div_lt_one bpos).mpr bg
  have one (m : ℕ) : Tendsto (primeShare (A m)) atTop (𝓝 (C*(1/B)^m)) := by
    have D := cylinder_density t n nc S sub (fun q => a q+b q*m)
    rw [show n=4*r^N from rfl,show S=splitSupport r from rfl,cylinder_mass rc en split] at D
    convert D using 1
    congr 1
    simp only [C,B,S,pow_add,pow_mul,prod_mul_distrib,← Finset.prod_pow,one_div,inv_pow,mul_inv_rev]
    ring
  obtain ⟨q,hq⟩ := ne
  have qp := prime q hq
  have qc := split q (mem_filter.mp hq).1
  have qgt : 1<(q:ℝ) := by exact_mod_cast qp.one_lt
  let E := fun K => cylinder t (q^(K+1)) ∅ (fun _ => 0)
  let e := fun K : ℕ => (1/(2*((q-1:ℕ):ℝ)))*(1/(q:ℝ))^K
  have eK (K : ℕ) : Tendsto (primeShare (E K)) atTop (𝓝 (e K)) := by
    have qq : (q^(K+1))%3≠0 := by rw [Nat.pow_mod,qc]; simp
    have D := cylinder_density t (q^(K+1)) qq ∅ (empty_subset _) (fun _=>0)
    rw [prod_empty,mul_one,Nat.totient_prime_pow_succ qp,Nat.cast_mul,Nat.cast_pow] at D
    convert D using 1
    congr 1
    simp [e,one_div,mul_inv_rev]
    ring
  have z : Tendsto e atTop (𝓝 0) := by
    have seq := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0≤1/(q:ℝ))
      ((div_lt_one (by linarith : 0<(q:ℝ))).mpr qgt)
    simpa [e] using seq.const_mul (1/(2*((q-1:ℕ):ℝ)))
  have H := (hasSum_geometric_of_lt_one (by positivity : 0≤1/B) blt).mul_left C
  apply infinite_union (A := A) (E := fun K => E K) (e := e) one ?_ ?_ eK z ?_
  · rintro m k p ⟨_,x,hx,mx⟩ ⟨_,y,hy,ky⟩
    have xy := Nat.eq_of_mul_eq_mul_left np (hx.trans hy.symm)
    subst y
    have eq := Nat.add_left_cancel ((mx q hq).symm.trans (ky q hq))
    exact Nat.eq_of_mul_eq_mul_left (bp q hq) eq
  · simpa [C,B,S,div_eq_mul_inv] using H.tendsto_sum_nat
  · rintro K m p hm ⟨pc,x,edge,vals⟩
    have hx : x≠0 := by
      intro h
      have : 0<gap t := by unfold gap; positivity
      simp [h] at edge
      omega
    have h1 : q∣n := Nat.dvd_of_mem_primeFactors (sub hq)
    have h2 : q^K∣x := by
      apply (qp.pow_dvd_iff_le_factorization hx).mpr
      rw [vals q hq]
      change K≤a q+b q*m
      have := Nat.mul_le_mul_right m (show 1≤b q from bp q hq)
      simp at this
      omega
    have hd : q^(K+1)∣p+gap t := by
      rw [←edge,pow_succ',mul_comm n x]
      simpa only [mul_comm] using Nat.mul_dvd_mul h1 h2
    obtain ⟨w,hw⟩ := hd
    exact ⟨pc,w,hw.symm,by simp⟩

/-- With initial exponents (b_q-1)/2 this is the full odd-parameter ray
2 v_q(x)+1=(2m+1)b_q when all b_q are odd. -/
theorem odd_ray_density {r N : ℕ} (rc : r%3=1) (en : 0<N)
    (split : ∀ q∈r.primeFactors,q%3=1) (ne : (splitSupport r).Nonempty)
    (b : ℕ→ℕ) (bp : ∀ q∈splitSupport r,0<b q) (t : ℕ) :
    Tendsto (primeShare (ray t r N (fun q => (b q-1)/2) b)) atTop
      (𝓝 ((1/(4*(r:ℝ)^N*∏ q∈splitSupport r,(q:ℝ)^((b q-1)/2))) /
        (1-1/(∏ q∈splitSupport r,(q:ℝ)^(b q))))) :=
  ray_density rc en split ne _ b bp t

#print axioms ray_density
#print axioms odd_ray_density
end ErdosStraus.PrimePositionRayMass
