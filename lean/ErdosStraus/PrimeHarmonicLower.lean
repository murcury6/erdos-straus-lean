import ErdosStraus.ReciprocalSieve
import ErdosStraus.SieveCutoff

/-! A lower bound of order log log X for the reciprocal primes in a fixed
reduced class, extracted from mathlib's real von Mangoldt pole bound. -/
namespace ErdosStraus.PrimeHarmonic

open Filter Topology Finset Real ArithmeticFunction ArithmeticFunction.vonMangoldt

noncomputable def term {Q : ℕ} (a : ZMod Q) (h : ℝ) (n : ℕ) : ℝ := by
  classical exact if n.Prime ∧ (n : ZMod Q)=a then 1/(n:ℝ)^(1+h) else 0

noncomputable def smooth {Q : ℕ} (a : ZMod Q) (h : ℝ) : ℝ := ∑' n, term a h n

noncomputable def reciprocalSum {Q : ℕ} (a : ZMod Q) (X : ℕ) : ℝ :=
  ∑ n ∈ range (X+1), term a 0 n

private theorem term_nonneg {Q : ℕ} (a : ZMod Q) (h : ℝ) (n : ℕ) :
    0 ≤ term a h n := by
  classical
  dsimp [term]; split <;> positivity

private theorem term_summable {Q : ℕ} (a : ZMod Q) {h : ℝ} (hh : 0<h) :
    Summable (term a h) := by
  classical
  apply (Real.summable_nat_rpow_inv.mpr (show 1<1+h by linarith)).of_nonneg_of_le
    (term_nonneg a h)
  intro n
  simp only [term,one_div]
  split <;> first | exact le_rfl | positivity

private noncomputable def nonPrime {Q : ℕ} (a : ZMod Q) (n : ℕ) : ℝ :=
  (if n.Prime then 0 else residueClass a n)/n

private theorem term_step {Q : ℕ} (a : ZMod Q) {h : ℝ} (hh : 0<h) (n : ℕ) :
    h*(residueClass a n / (n:ℝ)^(1+h)) ≤
      2*(term a (h/2) n - term a h n) + h*nonPrime a n := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term,nonPrime,Nat.not_prime_zero]
  have hn0 : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  by_cases hp : n.Prime
  · by_cases ha : (n:ZMod Q)=a
    · have hR : residueClass a n=Real.log n := by
        simp [residueClass,ha,vonMangoldt_apply_prime hp]
      have hpow : (n:ℝ)^(1+h)=(n:ℝ)^(1+h/2)*(n:ℝ)^(h/2) := by
        rw [← Real.rpow_add hn0]; congr 1; ring
      have hExp := Real.add_one_le_exp (Real.log n*(h/2))
      rw [← Real.rpow_def_of_pos hn0] at hExp
      simp only [term,hp,ha,and_self,if_true,hR,nonPrime,zero_div,mul_zero,add_zero]
      rw [hpow]
      field_simp
      nlinarith
    · simp [term,nonPrime,residueClass,hp,ha]
  · simp only [term,hp,false_and,if_false,sub_self,mul_zero,zero_add,nonPrime]
    apply mul_le_mul_of_nonneg_left _ hh.le
    apply div_le_div_of_nonneg_left (residueClass_nonneg a n) hn0
    simpa using (Real.rpow_le_rpow_of_exponent_le hn1 (show (1:ℝ)≤1+h by linarith))

private theorem smooth_step {Q : ℕ} [NeZero Q] {a : ZMod Q} (ha : IsUnit a) :
    ∃ B : ℝ, 0≤B ∧ ∀ h : ℝ, 0<h → h≤1 →
      (Q.totient:ℝ)⁻¹ ≤ 2*(smooth a (h/2)-smooth a h)+h*B := by
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  let D := ∑' n, nonPrime a n
  refine ⟨max 0 (C+D),le_max_left ..,?_⟩
  intro h hh hh1
  have hb := hC (x:=1+h) (show 1+h∈Set.Ioc (1:ℝ) 2 from ⟨by linarith,by linarith⟩)
  rw [add_sub_cancel_left] at hb
  have hlow := mul_le_mul_of_nonneg_left hb hh.le
  rw [mul_sub,mul_div_cancel₀ _ hh.ne'] at hlow
  let g (n : ℕ) := 2*(term a (h/2) n - term a h n) + h*nonPrime a n
  have hn : Summable (nonPrime a) := summable_residueClass_non_primes_div a
  have hd := (term_summable a (half_pos hh)).sub (term_summable a hh)
  have hg : Summable g := (hd.mul_left 2).add (hn.mul_left h)
  have hl : Summable (fun n : ℕ => h*(residueClass a n / (n:ℝ)^(1+h))) :=
    hg.of_nonneg_of_le (fun n => mul_nonneg hh.le (div_nonneg (residueClass_nonneg ..)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (term_step a hh)
  have hu := hl.tsum_le_tsum (term_step a hh) hg
  rw [tsum_mul_left] at hu
  rw [(hd.mul_left 2).tsum_add (hn.mul_left h), tsum_mul_left,tsum_mul_left,
    (term_summable a (half_pos hh)).tsum_sub (term_summable a hh)] at hu
  change _ ≤ 2*(smooth a (h/2)-smooth a h)+h*D at hu
  have hhB := mul_le_mul_of_nonneg_left (le_max_right 0 (C+D)) hh.le
  linarith

private noncomputable def dyadic (m : ℕ) : ℝ := (1/2:ℝ)^m

private theorem dyadic_pos (m : ℕ) : 0<dyadic m := by dsimp [dyadic]; positivity

/-- A positive lower amount of reciprocal mass is gained per dyadic scale. -/
theorem smooth_dyadic_lower {Q : ℕ} [NeZero Q] {a : ZMod Q} (ha : IsUnit a) :
    ∃ B : ℝ, ∀ m : ℕ, (m:ℝ)*(Q.totient:ℝ)⁻¹ ≤ 2*smooth a ((1/2:ℝ)^m) + B := by
  obtain ⟨B,hB,hs⟩ := smooth_step ha
  have h (m : ℕ) : (m:ℝ)*(Q.totient:ℝ)⁻¹ ≤ 2*smooth a (dyadic m) + 2*B*(1-dyadic m) := by
    induction m with
    | zero =>
      have hnn : 0 ≤ smooth a 1 := tsum_nonneg (term_nonneg a 1)
      simpa [dyadic] using (mul_nonneg (by norm_num : (0:ℝ)≤2) hnn)
    | succ m ih =>
      have hd : dyadic m≤1 := pow_le_one₀ (by norm_num) (by norm_num)
      have he := hs _ (dyadic_pos m) hd
      rw [show dyadic (m+1)=dyadic m/2 by simp [dyadic,pow_succ,div_eq_mul_inv]]
      push_cast
      linarith only [ih,he]
  refine ⟨2*B, fun m => (h m).trans ?_⟩
  change _ ≤ 2*smooth a (dyadic m)+2*B
  nlinarith only [mul_nonneg hB (dyadic_pos m).le]

private theorem smooth_le_cut {Q : ℕ} (a : ZMod Q) {h : ℝ} (hh : 0<h)
    {X : ℕ} (hX : 0<(X:ℝ)) (hcut : 8 ≤ h^2*Real.log X)
    (hzeta : (h/2)*(∑' n : ℕ, 1/(n:ℝ)^(1+h/2)) ≤ 2) :
    smooth a h ≤ reciprocalSum a X + 1 := by
  classical
  let f (n : ℕ) := 1/(n:ℝ)^(1+h/2)
  have hf : Summable f := by
    simpa [f,one_div] using (Real.summable_nat_rpow_inv.mpr (show 1<1+h/2 by linarith))
  let M := X+1
  have hcoef : 0 < (X:ℝ)^(h/2) := Real.rpow_pos_of_pos hX _
  have htail (n : ℕ) : term a h (n+M) ≤ ((X:ℝ)^(h/2))⁻¹*f (n+M) := by
    have hx : X≤n+M := by dsimp [M]; omega
    have hnm : 0<((n+M:ℕ):ℝ) := hX.trans_le (by exact_mod_cast hx)
    have he : ((n+M:ℕ):ℝ)^(1+h)=((n+M:ℕ):ℝ)^(h/2)*((n+M:ℕ):ℝ)^(1+h/2) := by
      rw [← Real.rpow_add hnm]; congr 1; ring
    simp only [term,f]
    split
    · rw [he,one_div,one_div,mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact inv_anti₀ hcoef (Real.rpow_le_rpow hX.le (by exact_mod_cast hx) (half_pos hh).le)
    · positivity
  have hfs : Summable (fun n : ℕ => f (n+M)) := (summable_nat_add_iff M).mpr hf
  have hts := ((summable_nat_add_iff M).mpr (term_summable a hh)).tsum_le_tsum htail
    (hfs.mul_left ((X:ℝ)^(h/2))⁻¹)
  rw [tsum_mul_left] at hts
  have hsumF := hf.sum_add_tsum_nat_add M
  have hsumF0 : 0≤∑ n ∈ range M,f n := Finset.sum_nonneg fun n _ => by dsimp [f]; positivity
  have hsumF' : (∑' n, f (n+M)) ≤ ∑' n,f n := by linarith only [hsumF,hsumF0]
  have hts' := hts.trans (mul_le_mul_of_nonneg_left hsumF' (inv_nonneg.mpr hcoef.le))
  have hbudget : 4 ≤ h*(X:ℝ)^(h/2) := by
    have he := Real.add_one_le_exp (Real.log X*(h/2))
    rw [← Real.rpow_def_of_pos hX] at he
    nlinarith only [hcut,hh,mul_le_mul_of_nonneg_left he hh.le]
  have hsz : (∑' n,f n) ≤ (X:ℝ)^(h/2) := by
    change h/2*(∑' n,f n) ≤ 2 at hzeta
    apply (mul_le_mul_iff_right₀ (half_pos hh)).mp
    linarith only [hbudget,hzeta]
  have hts1 : (∑' n,term a h (n+M)) ≤ 1 := by
    apply hts'.trans
    simpa [hcoef.ne'] using (mul_le_mul_of_nonneg_left hsz (inv_nonneg.mpr hcoef.le))
  have hhead : (∑ n ∈ range M, term a h n) ≤ reciprocalSum a X := by
    apply Finset.sum_le_sum
    intro n _
    simp only [term]
    split
    · rename_i hp
      have hnp : 0<(n:ℝ) := by exact_mod_cast hp.1.pos
      apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos hnp _)
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.1.one_le) (by linarith)
    · exact le_rfl
  rw [smooth,← (term_summable a hh).sum_add_tsum_nat_add M]
  exact add_le_add hhead hts1

private theorem eventually_dyadic_zeta :
    ∀ᶠ m : ℕ in atTop, (dyadic m/2)*(∑' n : ℕ, 1/(n:ℝ)^(1+dyadic m/2)) ≤ 2 := by
  have hzero : Tendsto dyadic atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht : Tendsto (fun m => 1+dyadic m/2) atTop (𝓝[>] (1:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall fun m => by
      change (1:ℝ)<1+dyadic m/2; linarith [dyadic_pos m]⟩
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (hzero.div_const 2)
  have h := (tendsto_sub_mul_tsum_nat_rpow.comp ht).eventually
    (eventually_le_nhds (by norm_num : (1:ℝ)<2))
  simpa [Function.comp_def] using h

private theorem dyadic_large_cut {X m : ℕ} (hX : 1<(X:ℝ)) (hm : 2≤m)
    (hs : 4*(m:ℝ) ≤ Real.log (Real.log X)) : 8 ≤ (dyadic m)^2 * Real.log X := by
  have hm' : 2≤(m:ℝ) := by exact_mod_cast hm
  have he : (2:ℝ)^(2*m+3) ≤ Real.log X := by
    rw [← Real.exp_log (Real.log_pos hX),← Real.exp_log (show (0:ℝ)<2 by norm_num),
      ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have hl : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [hs,hm',mul_le_mul_of_nonneg_left hl (show 0≤2*(m:ℝ)+3 by positivity)]
  have hpos := mul_le_mul_of_nonneg_left he (sq_nonneg (dyadic m))
  calc
    (8:ℝ) = (dyadic m)^2 * (2:ℝ)^(2*m+3) := by
      rw [pow_add, mul_comm 2 m,pow_mul]
      simp [dyadic]; field_simp; norm_num
    _ ≤ _ := hpos

/-- A uniform positive fraction of the logarithmic mass predicted by Mertens
is present in each fixed reduced class. The starting point may depend on it. -/
theorem eventually_reciprocal_lower {Q : ℕ} [NeZero Q] {a : ZMod Q} (ha : IsUnit a) :
    ∀ᶠ X : ℕ in atTop,
      Real.log (Real.log X)/(16*(Q.totient:ℝ)) ≤ reciprocalSum a X := by
  obtain ⟨B,hB⟩ := smooth_dyadic_lower ha
  let t (X : ℕ) := Real.log (Real.log X)
  let m (X : ℕ) := ⌊t X/4⌋₊
  have ht : Tendsto t atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp
    (ht.atTop_div_const (by norm_num : (0:ℝ)<4))
  let d : ℝ := Q.totient
  have hd : 0<d := by dsimp [d]; exact_mod_cast Q.totient.pos_of_neZero
  filter_upwards [eventually_gt_atTop (1:ℕ),hm.eventually_ge_atTop 2,
    hm.eventually eventually_dyadic_zeta,ht.eventually_ge_atTop (max 0 (16*d*(B+2)+16))]
    with X hX hmX hz hbig
  have h0 := (le_max_left ..).trans hbig
  have hlarge := (le_max_right ..).trans hbig
  have hlow : (m X:ℝ) ≤ t X/4 := Nat.floor_le (by positivity)
  have hhigh : t X/4 < (m X:ℝ)+1 := Nat.lt_floor_add_one _
  have hx' : 1<(X:ℝ) := by exact_mod_cast hX
  have hcut := dyadic_large_cut hx' hmX (by change 4*(m X:ℝ) ≤ t X; linarith)
  have hsum := smooth_le_cut a (dyadic_pos (m X)) (zero_lt_one.trans hx') hcut hz
  have hbound := hB (m X)
  change (m X:ℝ)*d⁻¹ ≤ 2*smooth a (dyadic (m X))+B at hbound
  have hmain : (m X:ℝ) ≤ (2*(reciprocalSum a X+1)+B)*d := by
    apply (div_le_iff₀ hd).mp
    rw [div_eq_mul_inv]
    linarith only [hbound,hsum]
  change t X/(16*d) ≤ reciprocalSum a X
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [hmain,hhigh,hlarge,h0]

/-- Prime reciprocal mass after a fixed lower cutoff; all residue data are natural numbers. -/
noncomputable def classReciprocal (Q a B X : ℕ) : ℝ :=
  ∑ q ∈ range (X+1), if q.Prime ∧ B<q ∧ q%Q=a then (1:ℝ)/q else 0

/-- Removing a fixed initial segment preserves a lower bound proportional
to the reciprocal of the number of reduced residue classes. -/
theorem eventually_classReciprocal_totient (Q a B : ℕ) (hQ : 0<Q) (ha : a<Q) (hcop : a.Coprime Q) :
    ∀ᶠ X : ℕ in atTop, SieveCutoff.logLog X/(32*(Q.totient:ℝ)) ≤ classReciprocal Q a B X := by
  classical
  letI : NeZero Q := ⟨hQ.ne'⟩
  have hU : IsUnit (a:ZMod Q) := (ZMod.isUnit_iff_coprime a Q).mpr hcop
  have hφ : 0<(Q.totient:ℝ) := by exact_mod_cast Q.totient.pos_of_neZero
  filter_upwards [eventually_reciprocal_lower hU,
    SieveCutoff.logLog_tendsto.eventually_ge_atTop (32*Q.totient*((B:ℝ)+1))] with X h hlarge
  let t := SieveCutoff.logLog X
  have hsmall : (B:ℝ)+1 ≤ t/(32*Q.totient) := (le_div_iff₀ (by positivity)).mpr (by
    dsimp [t]; linarith only [hlarge])
  change t/(16*Q.totient) ≤ reciprocalSum (a:ZMod Q) X at h
  have hcap : reciprocalSum (a:ZMod Q) X ≤ ((B:ℝ)+1)+classReciprocal Q a B X := by
    let s := (range (X+1)).filter (fun q => q≤B)
    have hs : s ⊆ range (B+1) := fun q hq => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hq).2)
    have hcard : (s.card:ℝ) ≤ (B:ℝ)+1 := by exact_mod_cast (card_le_card hs).trans_eq (card_range _)
    have hone : (∑ q ∈ range (X+1), (if q≤B then (1:ℝ) else 0)) = s.card := by
      simp [s,Finset.sum_boole]
    rw [reciprocalSum,classReciprocal]
    calc
      _ ≤ ∑ q ∈ range (X+1), ((if q≤B then (1:ℝ) else 0) +
          (if q.Prime ∧ B<q ∧ q%Q=a then (1:ℝ)/q else 0)) := by
        apply Finset.sum_le_sum
        intro q _
        have he : ((q:ZMod Q)=(a:ZMod Q)) ↔ q%Q=a := by
          rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha]
        simp only [term,add_zero,Real.rpow_one,he]
        by_cases hp : q.Prime ∧ q%Q=a
        · rw [if_pos hp]
          by_cases hc : B<q
          · rw [if_neg (not_le_of_gt hc),if_pos ⟨hp.1,hc,hp.2⟩,zero_add]
          · rw [if_pos (le_of_not_gt hc),if_neg (fun h => hc h.2.1),add_zero]
            exact (div_le_one (by exact_mod_cast hp.1.pos)).mpr (by exact_mod_cast hp.1.one_le)
        · have hn : ¬(q.Prime ∧ B<q ∧ q%Q=a) := fun h => hp ⟨h.1,h.2.2⟩
          rw [if_neg hp,if_neg hn,add_zero]
          split <;> norm_num
      _ ≤ _ := by rw [Finset.sum_add_distrib,hone]; linarith
  have he : t/(16*Q.totient)=2*(t/(32*Q.totient)) := by ring
  rw [he] at h
  linarith only [hsmall,h,hcap]

theorem eventually_classReciprocal (Q a B : ℕ) (hQ : 0<Q) (ha : a<Q) (hcop : a.Coprime Q) :
    ∀ᶠ X : ℕ in atTop, SieveCutoff.logLog X/(32*(Q:ℝ)) ≤ classReciprocal Q a B X := by
  have hφ : 0<(Q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  filter_upwards [eventually_classReciprocal_totient Q a B hQ ha hcop,
    SieveCutoff.logLog_tendsto.eventually_ge_atTop 0] with X h hX
  apply le_trans _ h
  exact div_le_div_of_nonneg_left hX (by positivity) (by gcongr; exact_mod_cast Nat.totient_le Q)

#print axioms eventually_reciprocal_lower
#print axioms eventually_classReciprocal_totient
#print axioms eventually_classReciprocal

end ErdosStraus.PrimeHarmonic
