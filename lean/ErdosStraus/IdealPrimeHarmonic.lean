import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic

namespace ErdosStraus.IdealPrimeHarmonic

open Finset Filter Topology NumberField UniqueFactorizationMonoid
open scoped nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

/-- Nonzero ideals of norm at most the cutoff. -/
noncomputable def bounded (X : ℕ) : Finset (Ideal (𝓞 K)) := by
  classical
  exact (Ideal.finite_setOf_absNorm_le (S:=𝓞 K) X).toFinset.filter (· ≠ ⊥)

@[simp] theorem mem_bounded {X : ℕ} {I : Ideal (𝓞 K)} :
    I ∈ bounded K X ↔ Ideal.absNorm I ≤ X ∧ I ≠ ⊥ := by
  classical simp [bounded]

/-- The prime ideals of norm at most the cutoff. -/
noncomputable def primes (X : ℕ) : Finset (Ideal (𝓞 K)) := by
  classical exact (bounded K X).filter (·.IsPrime)

noncomputable def weight (I : Ideal (𝓞 K)) : ℝ := (Ideal.absNorm I : ℝ)⁻¹

theorem weight_nonneg (I : Ideal (𝓞 K)) : 0 ≤ weight K I := by dsimp [weight]; positivity

private theorem small_weight {X : ℕ} {P : Ideal (𝓞 K)} (hP : P∈primes K X) :
    weight K P ≤ 1/2 := by
  classical
  obtain ⟨hb,hprime⟩ := Finset.mem_filter.mp hP
  have h0 : Ideal.absNorm P ≠ 0 := fun h => ((mem_bounded K).mp hb).2 (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm P ≠ 1 := fun h => hprime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  dsimp [weight]
  rw [← one_div]
  apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
  exact_mod_cast (show 2≤Ideal.absNorm P by omega)

set_option maxHeartbeats 800000 in
/-- Unique ideal factorization gives the finite Euler product inequality
needed for harmonic prime-ideal lower bounds. -/
theorem truncated_euler_bound (X : ℕ) :
    ∑ I∈bounded K X, weight K I ≤ ∏ P∈primes K X, (1-weight K P)⁻¹ := by
  classical
  let S := bounded K X
  let T := primes K X
  let D := S.sup (fun I => (normalizedFactors I).card)
  let code (I : S) (P : T) : Fin (D+1) :=
    ⟨(normalizedFactors I.val).count P.val, Nat.lt_succ_of_le
      ((Multiset.count_le_card ..).trans (Finset.le_sup (f:=fun I => (normalizedFactors I).card) I.2))⟩
  have subst (I : S) : I.val = ∏ P : T, P.val ^ (code I P).val := by
    obtain ⟨hX,hn⟩ := (mem_bounded K).mp I.2
    change I.val = ∏ P : T, P.val ^ (normalizedFactors I.val).count P.val
    rw [Finset.prod_coe_sort T (fun P => P ^ (normalizedFactors I.val).count P)]
    change I.val = ∏ P∈T, P ^ (normalizedFactors I.val).count P
    rw [← Finset.prod_multiset_count_of_subset,prod_normalizedFactors_eq_self hn]
    intro P hP
    have h := (Ideal.mem_normalizedFactors_iff hn).mp (Multiset.mem_toFinset.mp hP)
    have hN : 0<Ideal.absNorm I.val := Nat.pos_of_ne_zero (fun h => hn (Ideal.absNorm_eq_zero_iff.mp h))
    apply Finset.mem_filter.mpr
    exact ⟨(mem_bounded K).mpr ⟨(Nat.le_of_dvd hN (Ideal.absNorm_dvd_absNorm_of_le h.2)).trans hX,
      fun hz => hn (le_bot_iff.mp (hz ▸ h.2))⟩,h.1⟩
  have hinj : Function.Injective code := by
    intro I J he
    apply Subtype.ext
    calc
      I.val = _ := subst I
      _ = J.val := by rw [he,← subst J]
  let W (v : T → Fin (D+1)) := ∏ P : T, (weight K P.val) ^ (v P).val
  have hw (I : S) : weight K I.val = W (code I) := by
    conv_lhs => rw [subst I]
    simp [W,weight,map_prod,Finset.prod_inv_distrib,inv_pow]
  calc
    _ = ∑ I : S, W (code I) := by rw [← Finset.sum_coe_sort]; exact Finset.sum_congr rfl (fun I _ => hw I)
    _ ≤ ∑ v : T → Fin (D+1), W v := by
      rw [← Finset.sum_image (f:=W) (g:=code) (s:=Finset.univ) hinj.injOn]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ =>
        Finset.prod_nonneg (fun P _ => pow_nonneg (weight_nonneg K P.val) _))
    _ = ∏ P : T, ∑ j : Fin (D+1), (weight K P.val)^j.val :=
      (Fintype.prod_sum (fun (P:T) (j:Fin (D+1)) => (weight K P.val)^j.val)).symm
    _ ≤ ∏ P : T, (1-weight K P.val)⁻¹ := by
      apply Finset.prod_le_prod
      · intro P _; exact Finset.sum_nonneg fun _ _ => pow_nonneg (weight_nonneg ..) _
      intro P _
      have hp := weight_nonneg K P.val
      have hl : weight K P.val < 1 := (small_weight K P.2).trans_lt (by norm_num)
      rw [Fin.sum_univ_eq_sum_range]
      exact (hasSum_geometric_of_lt_one hp hl).summable.sum_le_tsum _ (fun _ _ => pow_nonneg hp _)
        |>.trans_eq (hasSum_geometric_of_lt_one hp hl).tsum_eq
    _ = _ := Finset.prod_coe_sort T (fun P => (1-weight K P)⁻¹)

private theorem bounded_mono {n m : ℕ} (h : n≤m) : bounded K n ⊆ bounded K m := by
  intro I hI
  exact (mem_bounded K).mpr ⟨((mem_bounded K).mp hI).1.trans h,((mem_bounded K).mp hI).2⟩

private theorem count_limit :
    Tendsto (fun n : ℕ => ((bounded K n).card : ℝ)/n) atTop (𝓝 (dedekindZeta_residue K)) := by
  classical
  have h := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply h.congr
  intro n
  change (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm I.val:ℝ)≤n}:ℝ)/n = _
  congr 2
  rw [← Fintype.card_coe (bounded K n),← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine ⟨fun I => ⟨I.val.val,(mem_bounded K).mpr ⟨by exact_mod_cast I.2,
    mem_nonZeroDivisors_iff_ne_zero.mp I.val.2⟩⟩,fun I =>
    ⟨⟨I.val,mem_nonZeroDivisors_iff_ne_zero.mpr ((mem_bounded K).mp I.2).2⟩,
    by exact_mod_cast ((mem_bounded K).mp I.2).1⟩,fun _ => rfl,fun _ => rfl⟩

private noncomputable def harmonic (X : ℕ) := ∑ I∈bounded K X, weight K I

private theorem dyadic_increment :
    ∃ d : ℝ, 0<d ∧ ∀ᶠ n : ℕ in atTop, d ≤ harmonic K (2*n) - harmonic K n := by
  classical
  let c := dedekindZeta_residue K
  have hc : 0<c := dedekindZeta_residue_pos K
  have hl : ∀ᶠ n : ℕ in atTop, 3*c/4 < ((bounded K n).card:ℝ)/n :=
    (count_limit K).eventually (lt_mem_nhds (by dsimp [c] at *; linarith))
  have hu : ∀ᶠ n : ℕ in atTop, ((bounded K n).card:ℝ)/n < 5*c/4 :=
    (count_limit K).eventually (gt_mem_nhds (by dsimp [c] at *; linarith))
  obtain ⟨M,hM⟩ := eventually_atTop.mp hl
  refine ⟨c/8,by positivity,?_⟩
  filter_upwards [hu,eventually_ge_atTop M,eventually_gt_atTop (0:ℕ)] with n hn hm hpos
  have h2 := hM (2*n) (by omega)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hpos
  push_cast at h2
  have low := (lt_div_iff₀ (by positivity : (0:ℝ)<2*n)).mp h2
  have up := (div_lt_iff₀ hn').mp hn
  let S := bounded K (2*n) \ bounded K n
  have sub := bounded_mono K (show n≤2*n by omega)
  have hcount : (S.card:ℝ)=((bounded K (2*n)).card:ℝ)-(bounded K n).card := by
    dsimp [S]; rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  have hsum : (S.card:ℝ)/(2*n) ≤ ∑ I∈S, weight K I := by
    rw [div_eq_mul_inv,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum; intro I hI
    obtain ⟨hX,hN⟩ := (mem_bounded K).mp (mem_sdiff.mp hI).1
    have hp : (0:ℝ)<Ideal.absNorm I := by
      exact_mod_cast Nat.pos_of_ne_zero (fun hz => hN (Ideal.absNorm_eq_zero_iff.mp hz))
    apply inv_anti₀ hp
    exact_mod_cast hX
  change _ ≤ (∑ I∈bounded K (2*n), weight K I) - ∑ I∈bounded K n, weight K I
  rw [← Finset.sum_sdiff_eq_sub sub]
  apply le_trans _ hsum
  rw [hcount,le_div_iff₀ (by positivity)]
  linarith

/-- The harmonic sum over all nonzero ideals of bounded norm grows at
least as a positive constant times the logarithm of the cutoff. -/
theorem eventually_ideal_harmonic_lower :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ X : ℕ in atTop, a*Real.log X ≤ ∑ I∈bounded K X, weight K I := by
  obtain ⟨d,hd,h⟩ := dyadic_increment K
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  have hs (m : ℕ) : d*m ≤ harmonic K (2^(M+m)) := by
    induction m with
    | zero => simpa [harmonic] using (sum_nonneg fun I (_:I∈bounded K (2^M)) => weight_nonneg K I)
    | succ m ih =>
      have hb := hM (2^(M+m)) ((Nat.le_add_right M m).trans (Nat.le_of_lt (Nat.lt_two_pow_self)))
      rw [show M+m.succ = (M+m)+1 by omega,pow_succ,mul_comm (2^(M+m)) 2,Nat.cast_succ]
      linarith
  refine ⟨d/(2*Real.log 2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2^(2*M+2):ℕ)] with X hX
  have hXpos : 0<X := (pow_pos (by decide : 0<2) _).trans_le hX
  let m := Nat.log 2 X
  have hm : 2*M+2 ≤ m := Nat.le_log_of_pow_le (by decide) hX
  have hsmall : 2^m≤X := Nat.pow_log_le_self 2 hXpos.ne'
  have hlog := Real.log_le_log (show (0:ℝ)<X by exact_mod_cast hXpos)
    (show (X:ℝ)≤(2:ℝ)^(m+1) by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) X).le)
  rw [Real.log_pow,Nat.cast_add_one] at hlog
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hterm := hs (m-M)
  rw [show M+(m-M)=m by omega,Nat.cast_sub (by omega)] at hterm
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (bounded_mono K hsmall)
    (fun I _ _ => weight_nonneg K I))
  change _ ≤ harmonic K (2^m)
  apply le_trans _ hterm
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hh : (m:ℝ)+1 ≤ 2*((m:ℝ)-M) := by exact_mod_cast (show (m:ℤ)+1≤2*((m:ℤ)-M) by omega)
  nlinarith only [mul_le_mul_of_nonneg_left hlog hd.le,
    mul_le_mul_of_nonneg_right hh (mul_nonneg hd.le hl.le)]

/-- For every number field the prime-ideal reciprocal sum eventually
exceeds one third of log log X. The cutoff may depend on the field. -/
theorem eventually_prime_ideal_harmonic_lower :
    ∀ᶠ X : ℕ in atTop, Real.log (Real.log X)/3 ≤ ∑ P∈primes K X, weight K P := by
  obtain ⟨a,ha,hA⟩ := eventually_ideal_harmonic_lower K
  have ht : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hA,eventually_gt_atTop (1:ℕ),ht.eventually_ge_atTop (-3*Real.log a)] with X h hX hlarge
  have hlog : 0<Real.log X := Real.log_pos (by exact_mod_cast hX)
  have hl := Real.log_le_log (mul_pos ha hlog) (h.trans (truncated_euler_bound K X))
  rw [Real.log_mul ha.ne' hlog.ne',Real.log_prod] at hl
  · have bound (P : Ideal (𝓞 K)) (hp : P∈primes K X) :
        Real.log ((1-weight K P)⁻¹) ≤ 2*weight K P := by
      have hu := small_weight K hp
      have hh := weight_nonneg K P
      have hp' : 0<1-weight K P := by linarith
      apply (Real.log_le_sub_one_of_pos (inv_pos.mpr hp')).trans
      rw [sub_le_iff_le_add,inv_le_comm₀ hp' (by positivity),← one_div,div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hh (show 0≤1/2-weight K P by linarith)]
    have hh := Finset.sum_le_sum bound
    rw [← Finset.mul_sum] at hh
    linarith
  · intro P hp
    have hu := small_weight K hp
    apply inv_ne_zero
    linarith

#print axioms truncated_euler_bound
#print axioms eventually_ideal_harmonic_lower
#print axioms eventually_prime_ideal_harmonic_lower

end ErdosStraus.IdealPrimeHarmonic
