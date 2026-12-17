import ErdosStraus.IndependentRatios

namespace ErdosStraus.Geometric

theorem prime_538561 : Nat.Prime 538561 := by norm_num

/-- The five auxiliary cofactors and the prime factors used in the source. -/
theorem cofactor_factorizations_538561 :
    (538561+1)/2=269281 ∧ (538561+2)/3=31*5791 ∧ (2*538561+1)/3=359041 ∧
    (538561+3)/4=13*10357 ∧ (3*538561+1)/4=7*19*3037 ∧
    ∀ q ∈ ([269281,31,5791,359041,13,10357,7,19,3037] : List ℕ), Nat.Prime q := by
  norm_num

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem no_cyclic_quartet_53281 {ds : List ℕ} (ht : ds.length=4)
    (hp : ∀d∈ds, 0<d) (he : (5:ℚ)/53281=unitSum ds) : ¬CyclicRatios 53281 ds := by
  intro hr
  have hne : ds≠[] := by rintro rfl; simp at ht
  have hs := (shape_iff_expansion (by decide : 0<53281)).mpr
    (expansion_of_rankOne (rankOne_of_inProgression (inProgression_of_cyclicRatios hne hp hr)) he)
  rw [ht] at hs
  have hc : check 5 53281 4=false := by decide +kernel
  rw [check_complete (by decide) hs] at hc
  contradiction

theorem quartet_53281_two_generators :
    ∃ ds : List ℕ, ds.length=4 ∧ (∀ d∈ds, 0<d) ∧ (5:ℚ)/53281=unitSum ds ∧
      (ds.map (reduced 53281 (commonScale 53281 ds)))=[22,22,3,33] ∧
      TwoGenerators 53281 ds ∧ ¬CyclicRatios 53281 ds := by
  let ds : List ℕ := [4542205250,4542205250,11625,127875]
  have hp : ∀ d ∈ ds, 0<d := by decide
  have he : (5:ℚ)/53281=unitSum ds := by norm_num [ds,unitSum_cons]
  refine ⟨ds,rfl,hp,he,by decide,?_,no_cyclic_quartet_53281 rfl hp he⟩
  exact twoGenerators_of_three_sizes (x:=85250) (y:=11625) (z:=127875)
    (by decide) (by decide) (by decide) (by decide)

end ErdosStraus.Geometric
