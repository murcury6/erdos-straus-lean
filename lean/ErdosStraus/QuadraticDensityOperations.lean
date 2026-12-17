import ErdosStraus.QuadraticDensity

namespace ErdosStraus.QuadraticDensity

theorem DensityOne.mono {P Q : ℕ → Prop} (hP : DensityOne P)
    (h : ∀ j, P j → Q j) : DensityOne Q :=
  fun ε hε => (hP ε hε).mono h

/-- A finite intersection of properties of density one has density one. -/
theorem DensityOne.finset_forall {ι : Type*} (s : Finset ι) {P : ι → ℕ → Prop}
    (h : ∀ i ∈ s, DensityOne (P i)) : DensityOne (fun j => ∀ i ∈ s, P i j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    refine ⟨0, fun X _ => ?_⟩
    have hcount : countWhere (fun j => ¬ ∀ i ∈ (∅ : Finset ι), P i j) X = 0 := by
      simp [countWhere]
    rw [hcount, Nat.cast_zero]
    exact mul_nonneg hε.le (Nat.cast_nonneg X)
  | @insert i s hi ih =>
    have h₁ := h i (Finset.mem_insert_self ..)
    have h₂ := ih (fun a ha => h a (Finset.mem_insert_of_mem ha))
    intro ε hε
    have hBoth := (h₁ (ε/2) (half_pos hε)).inter (h₂ (ε/2) (half_pos hε))
    rw [add_halves] at hBoth
    apply hBoth.mono
    intro j hj a ha
    rcases Finset.mem_insert.mp ha with rfl | hs
    · exact hj.1
    · exact hj.2 a hs

/-- In any unit residue class of an odd modulus, the arbitrarily numerous prime
divisors supplied by the density theorem may also exceed a prescribed cutoff. -/
theorem density_one_prime_factors_in_class_above (c u A M L B : ℕ)
    (hc : Odd c) (hu : u.Coprime c) (hM : 0 < M) :
    DensityOne (fun j => ∃ T : Finset ℕ, T.card = L ∧ ∀ q ∈ T,
      q.Prime ∧ q ≡ u [MOD c] ∧ q ∣ (A+M*j)^2+2 ∧ B < q) := by
  apply (density_one_prime_factors_in_class c u A M (L+B+1) hc hu hM).mono
  rintro j ⟨T,hcard,hT⟩
  have hbound : L ≤ (T \ Finset.range (B+1)).card := by
    have h := Finset.card_le_card_sdiff_add_card (s := T) (t := Finset.range (B+1))
    rw [hcard, Finset.card_range] at h
    omega
  obtain ⟨U,hUT,hU⟩ := Finset.exists_subset_card_eq hbound
  refine ⟨U,hU,?_⟩
  intro q hq
  obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp (hUT hq)
  obtain ⟨hp,hr,hq'⟩ := hT q hm
  exact ⟨hp,hr,hq',by simpa using hn⟩

end ErdosStraus.QuadraticDensity
