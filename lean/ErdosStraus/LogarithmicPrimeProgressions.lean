import ErdosStraus.LogarithmicProgressions
import ErdosStraus.PrimeHarmonicLower
import Mathlib.Analysis.PSeries

namespace ErdosStraus.BinomialShift

open Filter Finset

/-- The multiplicity threshold uses the individual parameter `j`. -/
def LocallyRich (k : ℕ) (f : ℕ → ℕ) (ε : ℝ) (j : ℕ) : Prop :=
  ∃ W : Finset (ℕ × ℕ × ℕ), (Real.log j)^ε ≤ (W.card:ℝ) ∧
    ∀ r ∈ W, StrictRepresentation k (f j) r

noncomputable def reciprocalOn (P : ℕ → Prop) (j : ℕ) : ℝ := by
  classical exact if P j then 1/(j:ℝ) else 0

private theorem reciprocalOn_nonneg (P : ℕ → Prop) (j : ℕ) : 0≤reciprocalOn P j := by
  classical unfold reciprocalOn; split <;> positivity

private theorem summable_of_dyadic {v : ℕ → ℝ} (hv : ∀ j, 0≤v j)
    (h : Summable fun d : ℕ => ∑ j ∈ Ico (2^d) (2^(d+1)), v j) : Summable v := by
  let b (d : ℕ) := ∑ j ∈ Ico (2^d) (2^(d+1)), v j
  have hb (d : ℕ) : 0≤b d := sum_nonneg fun j _ => hv j
  have he (d : ℕ) : ∑ j ∈ range (2^d), v j = v 0 + ∑ i ∈ range d, b i := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← sum_range_add_sum_Ico v (show 2^d ≤ 2^(d+1) by rw [pow_succ]; omega),
        ih,sum_range_succ,add_assoc]
  apply summable_of_sum_range_le (c:=v 0+∑' d,b d) hv
  intro n
  calc
    _ ≤ ∑ j ∈ range (2^n),v j := sum_le_sum_of_subset_of_nonneg
      (range_mono n.lt_two_pow_self.le) (fun j _ _ => hv j)
    _ ≤ _ := by rw [he]; exact add_le_add_left (h.sum_le_tsum _ (fun i _ => hb i)) _

/-- The insufficiently represented indices have a convergent reciprocal sum.
On the dyadic block `[2^d,2^(d+1))` their mass is `O(1/(d+1)^2)`. -/
theorem summable_exceptions_of_logAbundance {goodAt : ℕ → ℝ → Prop}
    (down : ∀ j, Antitone (goodAt j)) (h : LogAbundance goodAt 2) :
    ∃ ε : ℝ, 0<ε ∧ Summable (reciprocalOn fun j => ¬goodAt j ((Real.log j)^ε)) := by
  classical
  obtain ⟨ε,hε,C,_,hbound⟩ := h
  obtain ⟨D,hD⟩ := eventually_atTop.mp hbound
  let v := reciprocalOn fun j => ¬goodAt j ((Real.log j)^ε)
  have hv : ∀ j,0≤v j := reciprocalOn_nonneg _
  refine ⟨ε,hε,summable_of_dyadic hv ?_⟩
  have hc := (summable_nat_add_iff (f:=fun d : ℕ => 1/(d:ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  apply (hc.mul_left (2*C/(Real.log 2)^2)).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop D] with d hd
  let X := 2^(d+1)
  let s := (Ico (2^d) X).filter fun j => ¬goodAt j ((Real.log j)^ε)
  have hDX : D≤X := hd.trans (d.lt_succ_self.le.trans (d+1).lt_two_pow_self.le)
  have hcard : (s.card:ℝ) ≤ C*X*(Real.log X)^(-(2:ℝ)) := by
    apply le_trans _ (hD X hDX)
    apply Nat.cast_le.mpr
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun j hj => mem_range.mpr hj.1)
    intro j hj
    obtain ⟨hj,hn⟩ := mem_filter.mp hj
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hj
    have hj1 : 1≤j := (Nat.one_le_two_pow (n:=d)).trans hlo
    refine ⟨hhi,fun hh => hn (down j ?_ hh)⟩
    exact Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast hj1))
      (Real.log_le_log (by exact_mod_cast (show 0<j by omega)) (by exact_mod_cast hhi.le)) hε.le
  have hs : (∑ j ∈ Ico (2^d) X,v j) = ∑ j ∈ s,1/(j:ℝ) := by
    simp [s,v,reciprocalOn,sum_filter]
  have hmass : (∑ j ∈ s,1/(j:ℝ)) ≤ (s.card:ℝ)/(2:ℝ)^d := calc
    _ ≤ ∑ _j ∈ s,1/(2:ℝ)^d := sum_le_sum fun j hj =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Ico.mp (mem_filter.mp hj).1).1)
    _ = _ := by simp; ring
  rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun j _ => hv j)]
  change (∑ j ∈ Ico (2^d) X,v j) ≤ _
  rw [hs]
  apply hmass.trans ((div_le_div_of_nonneg_right hcard (by positivity)).trans_eq ?_)
  have hlog : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  dsimp only [X]
  push_cast
  rw [Real.log_pow,Real.rpow_neg (by positivity),Real.rpow_two,pow_succ]
  field_simp
  push_cast
  ring

/-- Every reduced prime progression retains a divergent reciprocal sum of
indices meeting the local multiplicity threshold, even past any fixed cutoff.
The exponent is uniform across all of these progressions. -/
theorem logAbundance_good_prime_mass {goodAt : ℕ → ℝ → Prop}
    (down : ∀ j, Antitone (goodAt j)) (h : LogAbundance goodAt 2) :
    ∃ ε : ℝ, 0<ε ∧ ∀ Q a B : ℕ, 0<Q → a<Q → a.Coprime Q → ∀ᶠ X : ℕ in atTop,
      SieveCutoff.logLog X/(64*(Q:ℝ)) ≤ ∑ q ∈ range (X+1),
        reciprocalOn (fun q => q.Prime ∧ B<q ∧ q%Q=a ∧ goodAt q ((Real.log q)^ε)) q := by
  classical
  obtain ⟨ε,hε,hs⟩ := summable_exceptions_of_logAbundance down h
  refine ⟨ε,hε,?_⟩
  intro Q a B hQ ha hco
  let v := reciprocalOn fun j => ¬ goodAt j ((Real.log j)^ε)
  let T := ∑' j,v j
  have hQr : 0<(Q:ℝ) := by exact_mod_cast hQ
  filter_upwards [PrimeHarmonic.eventually_classReciprocal Q a B hQ ha hco,
    SieveCutoff.logLog_tendsto.eventually_ge_atTop (64*Q*T)] with X hcount hlarge
  let good (q : ℕ) := q.Prime ∧ B<q ∧ q%Q=a ∧ goodAt q ((Real.log q)^ε)
  have hcap : PrimeHarmonic.classReciprocal Q a B X ≤
      (∑ q ∈ range (X+1),reciprocalOn good q)+T := calc
    _ ≤ ∑ q ∈ range (X+1),(reciprocalOn good q+v q) := by
      apply sum_le_sum
      intro q _
      change (if q.Prime ∧ B<q ∧ q%Q=a then (1:ℝ)/q else 0) ≤ _
      by_cases hp : q.Prime ∧ B<q ∧ q%Q=a
      · by_cases hr : goodAt q ((Real.log q)^ε) <;> simp [reciprocalOn,v,good,hp.1,hp.2.1,hp.2.2,hr]
      · rw [if_neg hp]
        exact add_nonneg (reciprocalOn_nonneg ..) (reciprocalOn_nonneg ..)
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add_left (hs.sum_le_tsum _ (fun q _ => reciprocalOn_nonneg _ q)) _
  have hsmall : T ≤ SieveCutoff.logLog X/(64*(Q:ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hlarge])
  have he : SieveCutoff.logLog X/(32*(Q:ℝ))=2*(SieveCutoff.logLog X/(64*(Q:ℝ))) := by ring
  rw [he] at hcount
  change _ ≤ ∑ q ∈ range (X+1),reciprocalOn good q
  linarith only [hsmall,hcount,hcap]

/-- Each fixed reduced class contains arbitrarily large prime parameters
with at least `(log q)^ε` strictly ordered triples. -/
theorem logAbundance_large_primes {goodAt : ℕ → ℝ → Prop}
    (down : ∀ j, Antitone (goodAt j)) (h : LogAbundance goodAt 2) :
    ∃ ε : ℝ, 0<ε ∧ ∀ Q a B : ℕ, 0<Q → a<Q → a.Coprime Q →
      ∃ q : ℕ, q.Prime ∧ B<q ∧ q%Q=a ∧ goodAt q ((Real.log q)^ε) := by
  classical
  obtain ⟨ε,hε,hm⟩ := logAbundance_good_prime_mass down h
  refine ⟨ε,hε,?_⟩
  intro Q a B hQ ha hcop
  obtain ⟨X,hpos,hbound⟩ := ((SieveCutoff.logLog_tendsto.eventually_gt_atTop 0).and
    (hm Q a B hQ ha hcop)).exists
  by_contra hno
  push_neg at hno
  have hz (q : ℕ) : reciprocalOn (fun q => q.Prime ∧ B<q ∧ q%Q=a ∧ goodAt q ((Real.log q)^ε)) q = 0 := by
    unfold reciprocalOn
    exact if_neg fun h => hno q h.1 h.2.1 h.2.2.1 h.2.2.2
  simp only [hz,sum_const_zero] at hbound
  have hQr : 0<(Q:ℝ) := by exact_mod_cast hQ
  exact (not_le_of_gt (div_pos hpos (by positivity))) hbound

theorem summable_exceptional_reciprocals {k : ℕ} {f : ℕ → ℕ} (h : LogRich k f 2) :
    ∃ ε : ℝ, 0<ε ∧ Summable (reciprocalOn fun j => ¬LocallyRich k f ε j) := by
  apply summable_exceptions_of_logAbundance (goodAt:=fun j t => ∃ W : Finset (ℕ × ℕ × ℕ),
    t≤(W.card:ℝ) ∧ ∀ r∈W, StrictRepresentation k (f j) r) _ h
  rintro _ _ _ ht ⟨W,hW,hw⟩
  exact ⟨W,ht.trans hW,hw⟩

theorem logRich_good_prime_progression_mass {k : ℕ} {f : ℕ → ℕ} (h : LogRich k f 2) :
    ∃ ε : ℝ, 0<ε ∧ ∀ Q a B : ℕ, 0<Q → a<Q → a.Coprime Q → ∀ᶠ X : ℕ in atTop,
      SieveCutoff.logLog X/(64*(Q:ℝ)) ≤ ∑ q ∈ range (X+1),
        reciprocalOn (fun q => q.Prime ∧ B<q ∧ q%Q=a ∧ LocallyRich k f ε q) q := by
  apply logAbundance_good_prime_mass (goodAt:=fun j t => ∃ W : Finset (ℕ × ℕ × ℕ),
    t≤(W.card:ℝ) ∧ ∀ r∈W, StrictRepresentation k (f j) r) _ h
  rintro _ _ _ ht ⟨W,hW,hw⟩
  exact ⟨W,ht.trans hW,hw⟩

theorem logRich_arbitrarily_large_primes {k : ℕ} {f : ℕ → ℕ} (h : LogRich k f 2) :
    ∃ ε : ℝ, 0<ε ∧ ∀ Q a B : ℕ, 0<Q → a<Q → a.Coprime Q →
      ∃ q : ℕ, q.Prime ∧ B<q ∧ q%Q=a ∧ LocallyRich k f ε q := by
  apply logAbundance_large_primes (goodAt:=fun j t => ∃ W : Finset (ℕ × ℕ × ℕ),
    t≤(W.card:ℝ) ∧ ∀ r∈W, StrictRepresentation k (f j) r) _ h
  rintro _ _ _ ht ⟨W,hW,hw⟩
  exact ⟨W,ht.trans hW,hw⟩

#print axioms summable_exceptional_reciprocals
#print axioms logRich_good_prime_progression_mass
#print axioms logRich_arbitrarily_large_primes

end ErdosStraus.BinomialShift
