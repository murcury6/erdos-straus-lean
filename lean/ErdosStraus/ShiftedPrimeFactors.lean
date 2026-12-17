import ErdosStraus.PrimeGapMass
import ErdosStraus.WeightedPrimeException

namespace ErdosStraus.PrimeGapSieve

open Filter Finset SieveCutoff PrimeHarmonic

private def candidates (h Z : ℕ) := (range (Z+1)).filter fun q => q.Prime ∧ h<q
private def localClasses (h q : ℕ) : Finset ℕ := if q%h=h-1 then {0,q-h} else {0}

private theorem local_classes_card {h q : ℕ} (hq : h<q) :
    (localClasses h q).card=1+(if q%h=h-1 then 1 else 0) := by
  have hn : (0:ℕ)≠q-h := by omega
  by_cases he : q%h=h-1 <;> simp [localClasses,he,hn]

private theorem dvd_of_last_residue {h q : ℕ} (hh : 0<h) (hc : q%h=h-1) : h∣q+1 := by
  by_cases h1 : h=1
  · rw [h1]; exact one_dvd _
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,hc,Nat.mod_eq_of_lt (show 1<h by omega),Nat.sub_add_cancel hh,Nat.mod_self]

private def gapMarks (h : ℕ) (hh : 0<h) : PrimeMarks where
  primes := candidates h
  residues := localClasses h
  count := fun p => ((p+h).primeFactors.filter fun q => h∣q+1).card
  prime := fun _ _ hq => (mem_filter.mp hq).2.1
  bound := fun _ => filter_subset ..
  reduced := by
    intro Z q hq a ha
    have hb := (mem_filter.mp hq).2.2
    simp only [localClasses] at ha
    split at ha <;> simp_all <;> omega
  size := by
    intro Z q hq
    rw [local_classes_card (mem_filter.mp hq).2.2]
    split <;> decide
  count_prime := by
    classical
    intro Z p hp s hs
    let F := (p+h).primeFactors.filter fun q => h∣q+1
    have hsub : (s.filter fun q => p%q∈localClasses h q)⊆insert p F := by
      intro q hq
      obtain ⟨hq,hr⟩ := mem_filter.mp hq
      obtain ⟨_,hprime,hbig⟩ := mem_filter.mp (hs hq)
      by_cases hz : p%q=0
      · exact mem_insert.mpr (Or.inl (((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)).resolve_left hprime.ne_one))
      · by_cases hlast : q%h=h-1
        · have he : p%q=q-h := by simpa [localClasses,hlast,hz] using hr
          have hd : q∣p+h := Nat.dvd_of_mod_eq_zero (by
            rw [Nat.add_mod,he,Nat.mod_eq_of_lt hbig,Nat.sub_add_cancel hbig.le,Nat.mod_self])
          exact mem_insert_of_mem (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
            ⟨hprime,hd,by omega⟩,dvd_of_last_residue hh hlast⟩)
        · simp [localClasses,hlast,hz] at hr
    exact (card_le_card hsub).trans (card_insert_le ..)

private theorem mass_identity {h : ℕ} (hh : 0<h) (Z : ℕ) :
    (∑ q∈(gapMarks h hh).primes Z,((gapMarks h hh).residues q).card/(q:ℝ)) =
      (∑ q∈candidates h Z,(q:ℝ)⁻¹)+classReciprocal h (h-1) h Z := by
  change (∑ q∈candidates h Z,(localClasses h q).card/(q:ℝ))=_
  unfold candidates classReciprocal
  rw [sum_filter,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro q _
  by_cases hq : q.Prime ∧ h<q
  · obtain ⟨hp,hn⟩ := hq
    rw [if_pos ⟨hp,hn⟩,if_pos ⟨hp,hn⟩,local_classes_card hn]
    by_cases he : q%h=h-1
    · simp [hp,hn,he,one_div]
      ring
    · simp [hp,hn,he,one_div]
  · have h' : ¬(q.Prime ∧ h<q ∧ q%h=h-1) := fun he => hq ⟨he.1,he.2.1⟩
    simp [hq,h']

/-- The number of deficient prime inputs has any logarithmic exponent
strictly below 1+1/(32 φ(h)). The threshold for deficiency is a positive
multiple of log log X distinct prime factors q of p+h with h dividing q+1. -/
theorem few_shifted_factors_for_gap (h : ℕ) (hh : 0<h) (δ : ℝ)
    (hδ : 0<δ) (hsmall : δ<1/(32*(h.totient:ℝ))) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧
        (((p+h).primeFactors.filter fun q => h∣q+1).card:ℝ)≤c*logLog X} : ℝ)
        ≤ 3*X*(Real.log X)^(-(1+δ)) := by
  let γ : ℝ := 1/(32*(h.totient:ℝ))
  let μ := 1+(δ+γ)/2
  have hd : δ<γ := hsmall
  have hc : (h-1).Coprime h := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    simp
  obtain ⟨C,hC⟩ := rational_prime_lower_above h
  have hε : 0<(γ-δ)/2 := by linarith
  apply exceptions_of_prime_marks (gapMarks h hh) (μ:=μ) (H:=1+δ) (by positivity)
    (by dsimp [μ]; linarith)
  filter_upwards [hC,eventually_classReciprocal_totient h (h-1) h hh (by omega) hc,
    logLog_tendsto.eventually_ge_atTop (C/((γ-δ)/2))] with Z hr hp hlarge
  rw [mass_identity]
  have hcost := (div_le_iff₀ hε).mp hlarge
  change logLog Z-C≤∑ q∈candidates h Z,(q:ℝ)⁻¹ at hr
  have hclass : γ*logLog Z≤classReciprocal h (h-1) h Z := by
    simpa [γ,div_eq_mul_inv,mul_comm] using hp
  dsimp only [μ]
  nlinarith only [hcost,hr,hclass]

theorem all_gaps_prime_factor_bounds (h : ℕ) (hh : 0<h) :
    ∃ c δ : ℝ, 0<c ∧ 0<δ ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧
        (((p+h).primeFactors.filter fun q => h∣q+1).card:ℝ)≤c*logLog X} : ℝ)
        ≤ 3*X*(Real.log X)^(-(1+δ)) := by
  let γ : ℝ := 1/(32*(h.totient:ℝ))
  have hφ := Nat.totient_pos.mpr hh
  have hγ : 0<γ := by dsimp [γ]; positivity
  obtain ⟨c,hc,he⟩ := few_shifted_factors_for_gap h hh (γ/2) (half_pos hγ) (half_lt_self hγ)
  exact ⟨c,γ/2,hc,half_pos hγ,he⟩

#print axioms few_shifted_factors_for_gap

end ErdosStraus.PrimeGapSieve
