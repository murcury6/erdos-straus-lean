import ErdosStraus.PrimePositionOppositeBias

namespace ErdosStraus.PrimePositionBiasGrowth

open Finset Filter FourPrimeTypeIDensity PrimeDensityDiagonal PrimePositionResidueDensity
open PrimePositionSimpleFactors PrimePositionThreeExact PrimePositionOppositeBias
open PrimePositionThreePowerTower SieveCutoff
open scoped Classical Topology

/-- The part of the divisor count of x² contributed by primes in one residue class. -/
def factorPart (M a x : ℕ) : ℕ :=
  ∏ q ∈ x.primeFactors, if q%M=a then 2*x.factorization q+1 else 1

private theorem marks_bound {k h p x M a : ℕ} (hk : 0<k) (hh : 0<h) (edge : k*x=p+h) :
    3^(marked p h M a (max h k)).card ≤ factorPart M a x := by
  let S := marked p h M a (max h k)
  let f (q : ℕ) := if q%M=a then 2*x.factorization q+1 else 1
  have hx : x≠0 := by intro e; simp [e] at edge; omega
  have sub : S ⊆ x.primeFactors := by
    intro q hq
    obtain ⟨src,big,_⟩ := mem_filter.mp hq
    obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp src
    rw [←edge] at dv
    have qk : k<q := (le_max_right h k).trans_lt big
    exact Nat.mem_primeFactors.mpr ⟨prime,(prime.dvd_mul.mp dv).resolve_left
      (fun d => qk.not_ge (Nat.le_of_dvd hk d)),hx⟩
  change 3^S.card ≤ ∏ q ∈ x.primeFactors, f q
  rw [← Finset.prod_const]
  apply (show ∏ _ ∈ S, 3 ≤ ∏ q ∈ S, f q from prod_le_prod' (fun q hq => ?_)).trans
    (prod_le_prod_of_subset_of_one_le' sub (fun q _ _ => by unfold f; split <;> omega))
  obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp (sub hq)
  have exp := prime.factorization_pos_of_dvd hx dv
  dsimp [f]
  rw [if_pos (mem_filter.mp hq).2.2]
  omega

/-- For every fixed divisor class and positive shift, that part of the
divisor count grows as a power of log p, even after any fixed loss 3^t.
The bound is over actual primes and all edges k*x=p+h. -/
theorem few_small_factor_parts (k h M a t : ℕ) (hk : 0<k) (hh : 0<h)
    (hm : 0<M) (ha : a<M) (unit : a.Coprime M) (δ : ℝ) (hd : 0<δ)
    (small : δ<1/(32*(M.totient:ℝ))) :
    ∃ e : ℝ, 0<e ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ ∃ x, k*x=p+h ∧
        (factorPart M a x:ℝ)<(3:ℝ)^t*(Real.log p)^e}:ℝ)
       ≤ 3*X*(Real.log X)^(-(1+δ)) := by
  obtain ⟨c,hc,sieve⟩ := few_shifted_factors_in_class h M a (max h k) hh (le_max_left ..)
    hm ha unit δ hd small
  let e := c*Real.log 3/2
  have log3 : 0<Real.log 3 := Real.log_pos (by norm_num)
  have ep : 0<e := by dsimp [e]; positivity
  refine ⟨e,ep,?_⟩
  have logTop : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [sieve,logTop.eventually_gt_atTop 0,
    (logLog_tendsto.const_mul_atTop hc).eventually_ge_atTop (2*(t:ℝ))] with X bound hX room
  apply le_trans _ bound
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset (fun p hp => mem_range.mpr hp.1))
  rintro p ⟨px,hp,x,edge,bad⟩
  refine ⟨px,hp,?_⟩
  by_contra! many
  let S := marked p h M a (max h k)
  change c*logLog X < (S.card:ℝ) at many
  have time : t≤S.card := by exact_mod_cast (show (t:ℝ)≤S.card by linarith)
  have powbd : (Real.log X)^e ≤ (3:ℝ)^(S.card-t) := by
    rw [←Real.rpow_natCast (3:ℝ) (S.card-t),Real.rpow_def_of_pos hX,
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3),Real.exp_le_exp,Nat.cast_sub time]
    change logLog X*(c*Real.log 3/2) ≤ _
    have m : c*logLog X/2≤(S.card:ℝ)-t := by linarith
    linarith only [mul_le_mul_of_nonneg_left m log3.le]
  have lp : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have lmono := Real.log_le_log (by exact_mod_cast hp.pos) (Nat.cast_le.mpr px.le : (p:ℝ)≤X)
  have pm := (Real.rpow_le_rpow lp lmono ep.le).trans powbd
  have b := mul_le_mul_of_nonneg_left pm (by positivity : (0:ℝ)≤3^t)
  rw [←pow_add,Nat.add_sub_of_le time] at b
  have fbound : (3:ℝ)^S.card≤factorPart M a x := by exact_mod_cast marks_bound (M:=M) (a:=a) hk hh edge
  exact (not_lt_of_ge (b.trans fbound)) bad

/-- Outside a density-zero set of inputs, all the admissible first
denominators enjoy this lower bound. -/
theorem factor_part_density (k h M a t : ℕ) (hk : 0<k) (hh : 0<h)
    (hm : 0<M) (ha : a<M) (unit : a.Coprime M) :
    ∃ e : ℝ, 0<e ∧ Tendsto (primeShare (fun p => ∃ x, k*x=p+h ∧
      (factorPart M a x:ℝ)<(3:ℝ)^t*(Real.log p)^e)) atTop (𝓝 0) := by
  let δ := 1/(64*(M.totient:ℝ))
  have tot : 0<(M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hd : 0<δ := by dsimp [δ]; positivity
  obtain ⟨e,he,hs⟩ := few_small_factor_parts k h M a t hk hh hm ha unit δ hd
    (by dsimp [δ]; apply one_div_lt_one_div_of_lt (by positivity); linarith)
  refine ⟨e,he,zero_of_few hd ?_⟩
  filter_upwards [hs] with X b
  exact b.trans (mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) X])
    (Real.rpow_nonneg (Real.log_natCast_nonneg _) _))

/-- On an eighth of all primes the opposite discrepancies themselves
grow polylogarithmically, while all four type counts grow as well. -/
theorem growing_opposite_eighth (t : ℕ) :
    ∃ e d : ℝ, 0<e ∧ 0<d ∧ Tendsto (primeShare (fun p =>
      paired t e p ∧ (Real.log p)^d ≤ (discrepancy 4 p (2*((p+gap t)/8)):ℝ)))
      atTop (𝓝 (1/8)) := by
  obtain ⟨e,ep,base⟩ := opposite_eighth t
  have gp : 0<gap t := by unfold gap; positivity
  obtain ⟨d,dp,grow⟩ := factor_part_density 8 (gap t) 3 1 t (by decide) gp
    (by decide) (by decide) (by decide)
  have flip := opposite_prime_density t 4 2 (by decide) (by decide) (by decide)
    (by intro q h; have div := Nat.dvd_of_mem_primeFactors h
        have eq := (Nat.dvd_prime Nat.prime_two).mp div
        have := (Nat.prime_of_mem_primeFactors h).two_le
        omega)
  refine ⟨e,d,ep,dp,transfer base (union_zero grow flip) ?_⟩
  intro p pp ok
  refine ⟨And.left,fun H => ⟨H,?_⟩⟩
  obtain ⟨strong,exception⟩ := not_or.mp ok
  have opp : opposite t 4 2 p := by by_contra miss; exact exception ⟨pp,miss⟩
  let x := (p+gap t)/8
  have edge : 8*x=p+gap t := Nat.mul_div_cancel' H.2.1
  have bound : (3:ℝ)^t*(Real.log p)^d ≤ factorPart 3 1 x := by
    by_contra! miss
    exact strong ⟨x,edge,miss⟩
  have mag := (opp x edge).2
  simp [H.1] at mag
  have mag' : (3:ℝ)^t*(discrepancy 4 p (2*x):ℝ) = factorPart 3 1 x := by
    change _ = (threeBias x:ℝ)
    exact_mod_cast mag
  rw [←mag'] at bound
  exact le_of_mul_le_mul_left bound (by positivity)

#print axioms few_small_factor_parts
#print axioms factor_part_density
#print axioms growing_opposite_eighth

end ErdosStraus.PrimePositionBiasGrowth
