import ErdosStraus.WeightedResidueSieve
import ErdosStraus.FlexibleSieveCutoff
import ErdosStraus.LogarithmicSieve

namespace ErdosStraus.PrimeGapSieve

open Finset Filter SieveCutoff

/-- Local residue tests for a statistic on prime inputs. One mark is
allowed from the input prime itself when the residue zero is tested. -/
structure PrimeMarks where
  primes : ℕ → Finset ℕ
  residues : ℕ → Finset ℕ
  count : ℕ → ℕ
  prime : ∀ Z q, q∈primes Z → q.Prime
  bound : ∀ Z, primes Z ⊆ range (Z+1)
  reduced : ∀ Z q, q∈primes Z → residues q ⊆ range q
  size : ∀ Z q, q∈primes Z → (residues q).card≤2
  count_prime : ∀ Z p, p.Prime → ∀ s⊆primes Z,
    (s.filter fun q => p%q∈residues q).card ≤ count p+1

set_option maxHeartbeats 1400000 in
private theorem selected_prime_moment (S : PrimeMarks) (θ a b μ A : ℝ)
    (hθ : θ∈Set.Icc (0:ℝ) 1) (ha : 0<a) (hab : a<b) (hb : b<1)
    (hμ : 0<μ) (hA : 0<A) (hroom : A≤θ*μ*a)
    (hmass : ∀ᶠ Z : ℕ in atTop, μ*logLog Z ≤ ∑ q∈S.primes Z, (S.residues q).card/(q:ℝ)) :
    ∀ᶠ X : ℕ in atTop, ∃ s⊆S.primes (powerPrimeCutoff b X),
      (∑ j∈range X,(1-θ)^((s.filter fun q => j%q∈S.residues q).card)) ≤
      3*X*(Real.log X)^(-A) := by
  classical
  let K := A+1
  let C := Real.exp 1*K+A
  have hK : 0<K := by dsimp [K]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  have htf := powerPrimeCutoff_tendsto (ha.trans hab)
  filter_upwards [eventually_gt_atTop (1:ℕ),htf.eventually_gt_atTop (1:ℕ),htf.eventually hmass,
    logLog_tendsto.eventually_ge_atTop 1,eventual_power_cutoffs b a 4 C ha hab hb (by norm_num) hC,
    BinomialShift.eventually_sqrt_error (A-1)] with X hX hZ hmassZ hlog hc hsqrt
  let Z := powerPrimeCutoff b X
  let m := depth C X
  obtain ⟨hd,_,_,hratio,herror⟩ := hc
  let wt (q : ℕ) := θ*((S.residues q).card/(q:ℝ))
  have hfull : A*logLog X ≤ ∑ q∈S.primes Z,wt q := calc
    _ ≤ (θ*μ*a)*logLog X := mul_le_mul_of_nonneg_right hroom (by linarith only [hlog])
    _ = θ*(μ*(a*logLog X)) := by ring
    _ ≤ θ*(μ*logLog Z) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio hμ.le) hθ.1
    _ ≤ _ := by simpa [wt,mul_sum] using mul_le_mul_of_nonneg_left hmassZ hθ.1
  have hcap (q : ℕ) (hq : q∈S.primes Z) : wt q≤1 := by
    have hn := (S.prime Z q hq).pos
    have hc := (card_le_card (S.reduced Z q hq)).trans_eq (card_range q)
    have hr : ((S.residues q).card:ℝ)/q≤1 :=
      (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hc)
    exact (mul_le_mul_of_nonneg_left hr hθ.1).trans (by simpa using hθ.2)
  obtain ⟨s,hs,hvmin,hvmax⟩ := BinomialShift.exists_subsum_within_one_weight (S.primes Z) wt
    (b:=1) (mul_nonneg hA.le (by linarith only [hlog])) zero_le_one hcap hfull
  refine ⟨s,hs,?_⟩
  let v := ∑ q∈s,wt q
  have hv : 0≤v := sum_nonneg fun q _ => mul_nonneg hθ.1 (by positivity)
  have hvmax' : v≤K*logLog X := by dsimp [v,K]; linarith only [hvmax,hlog]
  have hx : 1<(X:ℝ) := by exact_mod_cast hX
  have hexp : Real.exp (-v) ≤ (Real.log X)^(-A) := by
    rw [Real.rpow_def_of_pos (Real.log_pos hx),Real.exp_le_exp]
    change -v≤logLog X * -A
    dsimp [v]; linarith only [hvmin]
  have htail : v^(2*m+1)/(2*m+1).factorial ≤ (Real.log X)^(-A) := by
    apply FiniteSieve.factorial_tail_le_log_rpow hx hv hvmax'
    change C*logLog X≤((2*m:ℕ):ℝ)
    exact hd.trans (by exact_mod_cast (show m≤2*m by omega))
  have hsize := (card_le_card (hs.trans (S.bound Z))).trans_eq (card_range _)
  have hbudget : (∑ q∈s,θ*((S.residues q).card:ℝ))≤4*(Z:ℝ) := calc
    _ ≤ ∑ _q∈s,(2:ℝ) := by
      apply sum_le_sum
      intro q hq
      exact (mul_le_mul_of_nonneg_right hθ.2 (Nat.cast_nonneg _)).trans (by
        rw [one_mul]; exact_mod_cast S.size Z q (hs hq))
    _ = s.card*2 := by simp
    _ ≤ ((Z:ℝ)+1)*2 := by gcongr; exact_mod_cast hsize
    _ ≤ 4*(Z:ℝ) := by
      have hz : (1:ℝ)<Z := by exact_mod_cast hZ
      linarith only [hz]
  have hrem : (1+∑ q∈s,θ*((S.residues q).card:ℝ))^(2*m) ≤ (X:ℝ)*(Real.log X)^(-A) := by
    rw [sub_add_cancel] at hsqrt
    have hb : 0≤1+∑ q∈s,θ*((S.residues q).card:ℝ) :=
      add_nonneg zero_le_one (sum_nonneg fun _ _ => mul_nonneg hθ.1 (Nat.cast_nonneg _))
    exact (pow_le_pow_left₀ hb (add_le_add_left hbudget 1) _).trans (herror.trans hsqrt)
  apply (FiniteSieve.weighted_residue_moment s S.residues X m θ hθ
    (fun q hq => S.prime Z q (hs hq)) (fun q hq => S.reduced Z q (hs hq))).trans
  change X*(Real.exp (-v)+v^(2*m+1)/(2*m+1).factorial)+_≤_
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hexp htail) (Nat.cast_nonneg X))
    hrem).trans_eq (by ring)

/-- Any sieve with coefficient μ greater than one saves a positive power
of log X beyond the prime scale, even when c log log X hits are required. -/
theorem exceptions_of_prime_marks (S : PrimeMarks) {μ H : ℝ} (hH : 0<H) (hμ : H<μ)
    (hmass : ∀ᶠ Z : ℕ in atTop, μ*logLog Z ≤ ∑ q∈S.primes Z, (S.residues q).card/(q:ℝ)) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ (S.count p:ℝ)≤c*logLog X} : ℝ) ≤
      3*X*(Real.log X)^(-H) := by
  classical
  let A := (H+μ)/2
  have hA : H<A := by dsimp [A]; linarith
  have hAμ : A<μ := by dsimp [A]; linarith
  have hμ0 := hH.trans hμ
  let θ := (1+A/μ)/2
  have hfrac : 0<A/μ := div_pos (hH.trans hA) hμ0
  have hfrac1 : A/μ<1 := (div_lt_one hμ0).mpr hAμ
  have hθ0 : 0<θ := by dsimp [θ]; linarith
  have hθ1 : θ<1 := by dsimp [θ]; linarith
  have hroom : A≤θ*μ*θ := by
    have he : A/μ ≤ θ^2 := by dsimp [θ]; nlinarith only [sq_nonneg (1-A/μ)]
    have h := (div_le_iff₀ hμ0).mp he
    nlinarith only [h]
  let b := (1+θ)/2
  have hab : θ<b := by dsimp [b]; linarith
  have hb : b<1 := by dsimp [b]; linarith
  have hmoment := selected_prime_moment S θ θ b μ A ⟨hθ0.le,hθ1.le⟩ hθ0 hab hb hμ0
    (hH.trans hA) hroom hmass
  let fee := -Real.log (1-θ)
  have hfee : 0<fee := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  let c := (A-H)/(2*fee)
  have hc : 0<c := div_pos (sub_pos.mpr hA) (by positivity)
  have hcancel : 2*c*fee=A-H := by dsimp [c]; field_simp
  refine ⟨c,hc,?_⟩
  filter_upwards [hmoment,eventually_gt_atTop (1:ℕ),logLog_tendsto.eventually_ge_atTop (1/c)]
    with X hm hX hlarge
  obtain ⟨s,hs,hm⟩ := hm
  let E := (range X).filter fun p => p.Prime ∧ (S.count p:ℝ)≤c*logLog X
  have heq : {p : ℕ | p<X ∧ p.Prime ∧ (S.count p:ℝ)≤c*logLog X}=(E:Set ℕ) := by
    ext p; simp [E]
  rw [heq,Set.ncard_coe_finset]
  let L := Real.log X
  have hL : 0<L := Real.log_pos (by exact_mod_cast hX)
  have hsingle (p : ℕ) (hp : p∈E) :
      L^(-(A-H)) ≤ (1-θ)^((s.filter fun q => p%q∈S.residues q).card) := by
    obtain ⟨_,hpp,hfew⟩ := mem_filter.mp hp
    let n := (s.filter fun q => p%q∈S.residues q).card
    have hn : (n:ℝ)≤(S.count p:ℝ)+1 := by exact_mod_cast S.count_prime _ p hpp s hs
    have h1 : 1≤c*logLog X := by simpa [mul_comm] using (div_le_iff₀ hc).mp hlarge
    have hcount : (n:ℝ)≤2*c*logLog X := by linarith only [hn,hfew,h1]
    have hcost := mul_le_mul_of_nonneg_right hcount hfee.le
    rw [show 2*c*logLog X*fee=2*c*fee*logLog X by ring,hcancel] at hcost
    change L^(-(A-H)) ≤ (1-θ)^n
    rw [←Real.rpow_natCast (1-θ) n,Real.rpow_def_of_pos hL,Real.rpow_def_of_pos (by linarith : 0<1-θ),
      Real.exp_le_exp]
    change logLog X * -(A-H) ≤ _
    dsimp [fee] at hcost
    linarith only [hcost]
  have htot : E.card*L^(-(A-H)) ≤ 3*X*L^(-A) := calc
    _ = ∑ _p∈E,L^(-(A-H)) := by simp
    _ ≤ ∑ p∈E,(1-θ)^((s.filter fun q => p%q∈S.residues q).card) := sum_le_sum hsingle
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun _ _ _ => pow_nonneg (sub_nonneg.mpr hθ1.le) _)).trans hm
  change (E.card:ℝ)≤3*X*L^(-H)
  apply (le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hL (-(A-H))))
  rw [mul_assoc,←Real.rpow_add hL,show -H + -(A-H) = -A by ring]
  exact htot

#print axioms exceptions_of_prime_marks

end ErdosStraus.PrimeGapSieve
