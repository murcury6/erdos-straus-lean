import ErdosStraus.PrimePositionResidueDensity
import ErdosStraus.FourPrimeTypeIDensity

namespace ErdosStraus.PrimePositionFiveSieve

open Filter Finset FourPrimeTypeIDensity PrimeDensityDiagonal SieveCutoff
open scoped Classical Topology

/-- A prime in the class −1 modulo five divides p+5. -/
def hasFactor (p : ℕ) : Prop := (marked p 5 5 4 5).Nonempty

theorem factor_at_second {p : ℕ} (h4 : p%4=3) (h : hasFactor p) :
    ∃ q∈(p/4+2).primeFactors, q%5=4 := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨hd,_,hr⟩ := mem_filter.mp hq
  obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hd
  have he : p+5 = 4*(p/4+2) := by omega
  rw [he] at dvd
  have nq : ¬q∣4 := by
    intro hq4
    have := Nat.le_of_dvd (by decide : 0<4) hq4
    have := (mem_filter.mp hq).2.1
    omega
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨pr,(pr.dvd_mul.mp dvd).resolve_left nq,by omega⟩,hr⟩

/-- The exceptional count has a logarithmic power saving over the number of primes. -/
theorem few_missing (δ : ℝ) (hδ : 0<δ) (ht : δ<1/128) :
    ∀ᶠ X : ℕ in atTop, (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ ¬hasFactor p}:ℝ)
      ≤ 3*X*(Real.log X)^(-(1+δ)) := by
  obtain ⟨c,hc,hd⟩ := few_shifted_factors_in_class 5 5 4 5 (by decide) le_rfl
    (by decide) (by decide) (by decide) δ hδ (by rw [show Nat.totient 5=4 by decide]; norm_num at *; exact ht)
  filter_upwards [hd,logLog_tendsto.eventually_ge_atTop 0] with X bound hX
  apply le_trans _ bound
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1)
  rintro p ⟨hp,pr,miss⟩
  refine ⟨hp,pr,?_⟩
  have empty : marked p 5 5 4 5=∅ := Finset.not_nonempty_iff_eq_empty.mp miss
  simpa [empty] using mul_nonneg hc.le hX

theorem missing_density_zero : Tendsto (primeShare (fun p => ¬hasFactor p)) atTop (𝓝 0) := by
  let δ : ℝ := 1/256
  have hδ : 0<δ := by norm_num [δ]
  have hc := few_missing δ hδ (by norm_num [δ])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℕ => (0:ℝ))
    (h:=fun X : ℕ => (12/Real.log 2)*(Real.log X)^(-δ)) tendsto_const_nhds ?_ ?_ ?_
  · simpa using (tendsto_const_nhds (x:=12/Real.log 2)).mul ((tendsto_rpow_neg_atTop hδ).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  · exact Eventually.of_forall fun X => by unfold primeShare; positivity
  filter_upwards [hc,eventually_ge_atTop (10:ℕ)] with X hcount hX
  have hlog := Real.log_pos (by exact_mod_cast (show 1<X by omega) : (1:ℝ)<X)
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hlower := BinomialShift.prime_count_interval_lower hX
  have hXpos : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hpos : 0<(((range X).filter Nat.Prime).card:ℝ) :=
    (div_pos (mul_pos (by positivity) hXpos) hlog).trans_le hlower
  unfold primeShare
  apply (div_le_iff₀ hpos).mpr
  apply hcount.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hlower (by positivity))
  rw [show -(1+δ)=(-1:ℝ)+(-δ) by ring,Real.rpow_add hlog,Real.rpow_neg_one]
  apply le_of_eq
  field_simp
  ring

#print axioms factor_at_second
#print axioms few_missing
#print axioms missing_density_zero
end ErdosStraus.PrimePositionFiveSieve
