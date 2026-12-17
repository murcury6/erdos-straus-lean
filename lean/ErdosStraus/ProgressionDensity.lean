import ErdosStraus.QuadraticDensity

namespace ErdosStraus.QuadraticDensity

/-- A finite initial interval does not affect a density-one assertion. -/
theorem density_one_eventually {P : ℕ → Prop} {b : ℕ} (hP : ∀ j ≥ b, P j) :
    DensityOne P := by
  classical
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_ge ((b:ℝ)/ε)
  refine ⟨N, fun X hX => ?_⟩
  have sub : ((Finset.range X).filter fun j => ¬P j) ⊆ Finset.range b := by
    intro j hj
    exact Finset.mem_range.mpr (lt_of_not_ge fun hjb => (Finset.mem_filter.mp hj).2 (hP j hjb))
  have hc : countWhere (fun j => ¬P j) X ≤ b := by
    rw [countWhere_eq]
    simpa using Finset.card_le_card sub
  calc
    _ ≤ (b:ℝ) := by exact_mod_cast hc
    _ ≤ ε*X := by
      rw [mul_comm]
      exact (div_le_iff₀ hε).mp (hN.trans (by exact_mod_cast hX))

/-- A property holding with density one on each of finitely many residue
classes holds with density one among all indices. -/
theorem density_one_of_residue_classes {P : ℕ → Prop} (k : ℕ) (hk : 0<k)
    (h : ∀ i : Fin k, DensityOne (fun m => P (i.val+k*m))) : DensityOne P := by
  classical
  intro ε hε
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have each (i : Fin k) := h i (ε/k) (div_pos hε hk')
  choose C hC using each
  refine ⟨Finset.univ.sup C,fun X hX => ?_⟩
  let bad (i : Fin k) := (Finset.range X).filter fun j => ¬P (i.val+k*j)
  let cover (i : Fin k) := (bad i).image fun j => i.val+k*j
  have sub : ((Finset.range X).filter fun j => ¬P j) ⊆ Finset.univ.biUnion cover := by
    intro j hj
    obtain ⟨hjX,hp⟩ := Finset.mem_filter.mp hj
    let i : Fin k := ⟨j%k,Nat.mod_lt j hk⟩
    have he : i.val+k*(j/k)=j := Nat.mod_add_div j k
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨j/k,?_,he⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Nat.div_le_self ..).trans_lt (Finset.mem_range.mp hjX)),?_⟩
    rwa [he]
  have hcard : countWhere (fun j => ¬P j) X ≤ ∑ i : Fin k, (bad i).card := by
    calc
      _ ≤ (Finset.univ.biUnion cover).card := by rw [countWhere_eq]; exact Finset.card_le_card sub
      _ ≤ ∑ i : Fin k, (cover i).card := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.card_image_le
  calc
    _ ≤ ((∑ i : Fin k, (bad i).card : ℕ):ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _i : Fin k, (ε/k)*X := by
      push_cast
      apply Finset.sum_le_sum
      intro i hi
      simpa only [countWhere_eq,bad] using hC i X ((Finset.le_sup (f:=C) hi).trans hX)
    _ = _ := by simp; field_simp

end ErdosStraus.QuadraticDensity
