import ErdosStraus.LogarithmicSieve
import ErdosStraus.PrimeHarmonicLower

namespace ErdosStraus.BinomialShift

open Finset Filter
open ErdosStraus.SieveCutoff

/-- An indexed list of shifts. Each selected prime progression gives one
root of the shifted input and ensures that the shift divides q+1. -/
structure ProgressionMarks (k : ℕ) (f : ℕ → ℕ) where
  indices : Finset ℕ
  shift : ℕ → ℕ
  inj : Set.InjOn shift indices
  modulus : ℕ → ℕ
  classes : ℕ → Finset ℕ
  cutoff : ℕ
  large : k ≤ cutoff
  bounded : ∀ i ∈ indices, shift i ≤ cutoff
  normalized : ∀ j i, i ∈ indices → shift i < f j ∧ k ∣ f j + shift i
  reduced : ∀ i ∈ indices, 0 < modulus i ∧ ∀ a ∈ classes i, a < modulus i ∧ a.Coprime (modulus i)
  roots : ∀ i ∈ indices, ∀ q, q.Prime → cutoff < q → q % modulus i ∈ classes i →
    ∃ u < q, shift i ∣ q+1 ∧ ∀ j, j%q=u → q ∣ f j+shift i

namespace ProgressionMarks

variable {k : ℕ} {f : ℕ → ℕ} (P : ProgressionMarks k f)

def active (q : ℕ) : Finset ℕ :=
  P.indices.filter fun i => q.Prime ∧ P.cutoff < q ∧ q % P.modulus i ∈ P.classes i

private noncomputable def root (q i : ℕ) : ℕ := if h : i ∈ P.active q then
  (P.roots i (mem_filter.mp h).1 q (mem_filter.mp h).2.1
    (mem_filter.mp h).2.2.1 (mem_filter.mp h).2.2.2).choose else 0

private theorem root_spec {q i : ℕ} (hi : i ∈ P.active q) :
    P.root q i < q ∧ P.shift i ∣ q+1 ∧ ∀ j, j%q=P.root q i → q ∣ f j+P.shift i := by
  unfold root
  rw [dif_pos hi]
  exact (P.roots i (mem_filter.mp hi).1 q (mem_filter.mp hi).2.1
    (mem_filter.mp hi).2.2.1 (mem_filter.mp hi).2.2.2).choose_spec

private theorem root_injective (q : ℕ) : Set.InjOn (P.root q) (P.active q) := by
  intro i hi j hj he
  obtain ⟨hi',_,hq,_⟩ := mem_filter.mp hi
  obtain ⟨hj',_,_,_⟩ := mem_filter.mp hj
  have hri := P.root_spec hi
  have hrj := P.root_spec hj
  let u := P.root q i
  have hu : u%q=u := Nat.mod_eq_of_lt hri.1
  have h₁ := hri.2.2 u hu
  have h₂ := hrj.2.2 u (hu.trans he)
  have hmod := (Nat.modEq_zero_iff_dvd.mpr h₁).trans (Nat.modEq_zero_iff_dvd.mpr h₂).symm
  have hh := Nat.ModEq.add_left_cancel' (f u) hmod
  apply P.inj hi' hj'
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt ((P.bounded i hi').trans_lt hq),
    Nat.mod_eq_of_lt ((P.bounded j hj').trans_lt hq)] using hh

noncomputable def system : ShiftMarkSystem k f where
  shifts := P.indices.image P.shift
  residues q := (P.active q).image (P.root q)
  reduced q u hu := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (P.root_spec hi).1
  number q := by
    rw [card_image_of_injOn P.inj]
    exact card_image_le.trans (card_le_card (filter_subset ..))
  shift j h hh := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    exact P.normalized j i hi
  sound j q _ _ hj := by
    obtain ⟨i,hi,he⟩ := mem_image.mp hj
    exact ⟨P.shift i,mem_image_of_mem _ (mem_filter.mp hi).1,(P.root_spec hi).2.1,
      (P.root_spec hi).2.2 j he.symm⟩

theorem mass_eq_sum_classes (X : ℕ) :
    2*P.system.mass X =
      ∑ i ∈ P.indices, ∑ a ∈ P.classes i, ∑ q ∈ range (X+1),
        if q.Prime ∧ P.cutoff < q ∧ q % P.modulus i = a then (1:ℝ)/q else 0 := by
  classical
  have inner (q : ℕ) : (∑ i ∈ P.indices, ∑ a ∈ P.classes i,
      if q.Prime ∧ P.cutoff < q ∧ q % P.modulus i = a then (1:ℝ)/q else 0) =
      ((P.active q).card : ℝ)/q := by
    by_cases h : q.Prime ∧ P.cutoff < q
    · simp only [h.1,h.2,true_and,Finset.sum_ite_eq,active]
      rw [← sum_filter, sum_const,nsmul_eq_mul]
      ring
    · suffices ∀ i, ¬(q.Prime ∧ P.cutoff < q ∧ q % P.modulus i ∈ P.classes i) by
        have hh (i a : ℕ) : ¬(q.Prime ∧ P.cutoff < q ∧ q % P.modulus i=a) :=
          fun v => h ⟨v.1,v.2.1⟩
        simp [active,this,hh]
      exact fun _ v => h ⟨v.1,v.2.1⟩
  conv_rhs =>
    enter [2,i]; rw [sum_comm]
  rw [sum_comm (s:=P.indices)]
  unfold ShiftMarkSystem.mass
  rw [Finset.mul_sum, sievePrimes, sum_filter]
  apply sum_congr rfl
  intro q _
  rw [inner]
  change (if q.Prime ∧ ¬q ∣ k then 2*(1/2*((((P.active q).image (P.root q)).card:ℝ)/q)) else 0) = _
  rw [card_image_of_injOn (P.root_injective q)]
  by_cases hp : q.Prime ∧ ¬q ∣ k
  · rw [if_pos hp]; ring
  · rw [if_neg hp]
    suffices P.active q=∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨_,hprime,hlarge,_⟩ := mem_filter.mp hi
    rcases not_and_or.mp hp with h | h
    · exact h hprime
    · by_cases hk : k=0
      · subst k
        obtain ⟨hsmall,hd⟩ := P.normalized 0 i (mem_filter.mp hi).1
        simp at hd
        omega
      exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk) (P.large.trans_lt hlarge)) (not_not.mp h)

/-- The sieve mass retains the proportion of reduced residue classes
selected for each shift, including highly composite moduli. -/
theorem eventually_mass_lower_totient :
    ∀ᶠ X : ℕ in atTop,
      (∑ i ∈ P.indices, ((P.classes i).card:ℝ)/(64*(P.modulus i).totient)) * logLog X ≤ P.system.mass X := by
  have each : ∀ᶠ X : ℕ in atTop, ∀ i ∈ P.indices, ∀ a ∈ P.classes i,
      logLog X/(32*((P.modulus i).totient:ℝ)) ≤ PrimeHarmonic.classReciprocal (P.modulus i) a P.cutoff X := by
    apply (eventually_all_finset _).mpr
    intro i hi
    apply (eventually_all_finset _).mpr
    intro a ha
    exact PrimeHarmonic.eventually_classReciprocal_totient _ _ _ (P.reduced i hi).1
      ((P.reduced i hi).2 a ha).1 ((P.reduced i hi).2 a ha).2
  filter_upwards [each] with X h
  have hn := Finset.sum_le_sum (s:=P.indices) (fun i hi =>
    Finset.sum_le_sum (s:=P.classes i) (fun a ha => h i hi a ha))
  have he := P.mass_eq_sum_classes X
  change 2*P.system.mass X = ∑ i ∈ P.indices, ∑ a ∈ P.classes i,
    PrimeHarmonic.classReciprocal (P.modulus i) a P.cutoff X at he
  rw [← he] at hn
  simp only [Finset.sum_const,nsmul_eq_mul] at hn
  have hcalc : 2*((∑ i ∈ P.indices, ((P.classes i).card:ℝ)/(64*(P.modulus i).totient))*logLog X)
      = ∑ i ∈ P.indices, ((P.classes i).card:ℝ) * (logLog X/(32*(P.modulus i).totient)) := by
    rw [Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  linarith only [hcalc,hn]

/-- Each selected class also gives a lower bound using the modulus itself. -/
theorem eventually_mass_lower :
    ∀ᶠ X : ℕ in atTop,
      (∑ i ∈ P.indices, ((P.classes i).card:ℝ)/(64*P.modulus i)) * logLog X ≤ P.system.mass X := by
  filter_upwards [P.eventually_mass_lower_totient,logLog_tendsto.eventually_ge_atTop 0] with X h hX
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_right (sum_le_sum fun i hi => ?_) hX
  have hφ : 0<((P.modulus i).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (P.reduced i hi).1
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by gcongr; exact_mod_cast Nat.totient_le (P.modulus i))

#print axioms eventually_mass_lower_totient

end ProgressionMarks
end ErdosStraus.BinomialShift
