import ErdosStraus.PrimeMultiplierSieve
import ErdosStraus.PrimeHarmonicLower
import Mathlib.NumberTheory.Harmonic.Bounds

namespace ErdosStraus.PrimeMultiplierTail

open Filter Finset PrimeMultiplierLaw PrimeMultiplierSieve PrimeHarmonic Real
open scoped Topology Classical

private def shifts (F D q : ℕ) : Finset ℕ :=
  (Icc 1 D).filter (fun i => q%(F*i)=F*i-1)

private def tests (F D q : ℕ) : Finset ℕ := (shifts F D q).image (fun i => q-i)

private def primes (D X : ℕ) : Finset ℕ := (range (X+1)).filter (fun q => q.Prime ∧ D<q)

private theorem test_card {F D q : ℕ} (h : D<q) :
    (tests F D q).card=(shifts F D q).card := by
  apply card_image_of_injOn
  intro i hi j hj eq
  have hi' := (mem_Icc.mp (mem_filter.mp hi).1).2
  have hj' := (mem_Icc.mp (mem_filter.mp hj).1).2
  change q-i=q-j at eq
  omega

private theorem weights (F D X : ℕ) :
    ∑ q ∈ primes D X, ((shifts F D q).card:ℝ)/q =
      ∑ i ∈ Icc 1 D, classReciprocal (F*i) (F*i-1) D X := by
  classical
  unfold primes shifts classReciprocal
  rw [sum_comm]
  rw [sum_filter]
  apply sum_congr rfl
  intro q _
  by_cases h : q.Prime ∧ D<q
  · simp only [h]
    rw [← sum_filter]
    simp [div_eq_mul_inv]
  · simp [h,show ∀ b : Prop, ¬(q.Prime ∧ D<q ∧ b) from fun _ h' => h ⟨h'.1,h'.2.1⟩]

private theorem exponential_certificate (K D X M a : ℕ) (hM : 0<M) :
    tail K (X+1) M a ≤ exp (-(∑ i ∈ Icc 1 D, classReciprocal
       (K.factorial*i) (K.factorial*i-1) D X)) := by
  let F := K.factorial
  let S := primes D X
  have loc (q : ℕ) (hq : q∈S) : q.Prime ∧ D<q := (mem_filter.mp hq).2
  have testSize (q : ℕ) (hq : q∈S) : (shifts F D q).card ≤ q.totient := by
    rw [Nat.totient_prime (loc q hq).1]
    have le := card_filter_le (Icc 1 D) (fun i : ℕ => q%(F*i)=F*i-1)
    change ((Icc 1 D).filter _).card ≤ _
    rw [Nat.card_Icc] at le
    have := (loc q hq).2
    omega
  have bound := tail_le_product K (X+1) M a hM S (tests F D) (fun q hq => (loc q hq).1)
    (by
      intro q hq r hr
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
      obtain ⟨ip,ib⟩ := mem_Icc.mp (mem_filter.mp hi).1
      obtain ⟨prime,large⟩ := loc q hq
      refine ⟨by omega,(prime.coprime_iff_not_dvd.mpr ?_).symm⟩
      intro hd
      have := Nat.le_of_dvd (by omega : 0<q-i) hd
      omega)
    (by
      intro p pp pb q hq r hr cls
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
      obtain ⟨hI,hres⟩ := mem_filter.mp hi
      obtain ⟨ip,ib⟩ := mem_Icc.mp hI
      obtain ⟨_,large⟩ := loc q hq
      have fp : 0<F*i := Nat.mul_pos (Nat.factorial_pos _) ip
      have qle : q+1≤X+1 := by have := mem_range.mp (mem_filter.mp hq).1; omega
      have div : F*i ∣ q+1 := by
        have eq : q ≡ F*i-1 [MOD F*i] := hres.trans
          (Nat.mod_eq_of_lt (by omega : F*i-1<F*i)).symm
        have eq' := eq.add_right 1
        rw [Nat.sub_add_cancel fp] at eq'
        exact Nat.modEq_zero_iff_dvd.mp (eq'.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
      have marked := cls.add_right i
      rw [Nat.sub_add_cancel (by omega : i≤q)] at marked
      apply simultaneous_ratio (a:=i) (b:=1) pp pb qle
      · simpa [F] using div
      · simpa using Nat.modEq_zero_iff_dvd.mp (marked.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)))
  rw [← weights F D X,← sum_neg_distrib,exp_sum]
  apply bound.trans
  apply Finset.prod_le_prod
  · intro q hq
    rw [test_card (loc q hq).2]
    have qp : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (loc q hq).1.pos
    exact sub_nonneg.mpr ((div_le_one qp).mpr (by exact_mod_cast testSize q hq))
  · intro q hq
    rw [test_card (loc q hq).2]
    have qp : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (loc q hq).1.pos
    have le := div_le_div_of_nonneg_left (Nat.cast_nonneg (shifts F D q).card) qp
      (show (q.totient:ℝ)≤q by exact_mod_cast Nat.totient_le q)
    exact (show 1-((shifts F D q).card:ℝ)/q.totient ≤ -((shifts F D q).card/q:ℝ)+1 by linarith).trans
      (Real.add_one_le_exp _)

private theorem harmonic_budget (F : ℕ) (hF : 0<F) (A : ℝ) :
    ∃ D : ℕ, A ≤ ∑ i ∈ Icc 1 D, 1/(32*((F*i).totient:ℝ)) := by
  have top := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (32*F*A)
  obtain ⟨D,hd⟩ := top.exists
  refine ⟨D,?_⟩
  have hlog : 32*(F:ℝ)*A ≤ Real.log (D+1:ℕ) := by
    by_cases dz : D=0
    · simpa [dz] using hd
    · exact hd.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero dz) (by exact_mod_cast Nat.le_succ D))
  have hhar := hlog.trans (log_add_one_le_harmonic D)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hhar
  simp only [Rat.cast_inv,Rat.cast_natCast] at hhar
  have fp : (0:ℝ)<32*F := by positivity
  apply le_trans ((le_div_iff₀ fp).mpr (by linarith only [hhar]) : A≤(∑ i ∈ Icc 1 D,(i:ℝ)⁻¹)/(32*F))
  rw [sum_div]
  apply sum_le_sum
  intro i hi
  have ip := (mem_Icc.mp hi).1
  have tp : 0<(F*i).totient := Nat.totient_pos.mpr (Nat.mul_pos hF ip)
  have h := Nat.totient_le (F*i)
  have den : (0:ℝ)<32*(F*i).totient := by positivity
  rw [show (i:ℝ)⁻¹/(32*F)=1/(32*(F*i:ℕ):ℝ) by push_cast; ring]
  apply one_div_le_one_div_of_le den
  exact_mod_cast Nat.mul_le_mul_left 32 h

/-- For every fixed progression and every requested power A, the limiting
prime density of a failed simultaneous search is eventually at most
exp(-A log log X), that is, (log X)^(-A). -/
theorem faster_than_log_powers (K M a : ℕ) (hM : 0<M) (A : ℝ) :
    ∀ᶠ X : ℕ in atTop, tail K (X+1) M a ≤ exp (-A*SieveCutoff.logLog X) := by
  let F := K.factorial
  obtain ⟨D,budget⟩ := harmonic_budget F (Nat.factorial_pos _) A
  have each (i : ℕ) (hi : i∈Icc 1 D) := by
    have pos : 0<F*i := Nat.mul_pos (Nat.factorial_pos K) (mem_Icc.mp hi).1
    exact eventually_classReciprocal_totient (F*i) (F*i-1) D pos
      (by omega) (by
        have : Nat.Coprime (F*i-1) ((F*i-1)+1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
        rwa [Nat.sub_add_cancel pos] at this)
  filter_upwards [(Filter.eventually_all_finset (Icc 1 D)).2 each,
      SieveCutoff.logLog_tendsto.eventually_ge_atTop 0] with X all hlog
  apply (exponential_certificate K D X M a hM).trans
  apply exp_le_exp.mpr
  have bound := mul_le_mul_of_nonneg_right budget hlog
  rw [sum_mul] at bound
  have b : A*SieveCutoff.logLog X ≤ ∑ i∈Icc 1 D, classReciprocal (F*i) (F*i-1) D X := by
    apply bound.trans (sum_le_sum (fun i hi => ?_))
    rw [show 1/(32*((F*i).totient:ℝ))*SieveCutoff.logLog X =
      SieveCutoff.logLog X/(32*((F*i).totient:ℝ)) by ring]
    exact all i hi
  simpa only [neg_mul] using neg_le_neg b

/-- Increasing the common multiplier bound drives the limiting failure probability to zero. -/
theorem tail_tendsto_zero (K M a : ℕ) (hM : 0<M) :
    Tendsto (fun B => tail K B M a) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply squeeze_zero' (Eventually.of_forall (fun B => by unfold tail; positivity))
    (faster_than_log_powers K M a hM 1)
  exact tendsto_exp_atBot.comp (SieveCutoff.logLog_tendsto.const_mul_atTop_of_neg (by norm_num))

#print axioms faster_than_log_powers
#print axioms tail_tendsto_zero

end ErdosStraus.PrimeMultiplierTail
