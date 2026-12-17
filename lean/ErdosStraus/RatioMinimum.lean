import ErdosStraus.CyclicRatios
import ErdosStraus.GeometricExample

namespace ErdosStraus.Geometric

/-- Two positive rationals generate all pairwise stripped ratios. -/
def TwoGenerators (p : ℕ) (ds : List ℕ) : Prop :=
  ∃ q r : ℚ, 0<q ∧ 0<r ∧ ∀ d ∈ ds, ∀ f ∈ ds, ∃ i j : ℤ,
    (strip p d:ℚ)/strip p f = q^i*r^j

theorem twoGenerators_of_three_sizes {p x y z : ℕ} {ds : List ℕ}
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (h : ∀ d ∈ ds, strip p d=x ∨ strip p d=y ∨ strip p d=z) :
    TwoGenerators p ds := by
  let q : ℚ := (y:ℚ)/x
  let r : ℚ := (z:ℚ)/x
  have hq : 0<q := by dsimp [q]; positivity
  have hr : 0<r := by dsimp [r]; positivity
  have rel (d : ℕ) (hd : d ∈ ds) : ∃ i j : ℤ, (strip p d:ℚ) = x*q^i*r^j := by
    rcases h d hd with h | h | h
    · exact ⟨0,0,by simp [h]⟩
    · exact ⟨1,0,by simp [h,q]; field_simp⟩
    · exact ⟨0,1,by simp [h,r]; field_simp⟩
  refine ⟨q,r,hq,hr,?_⟩
  intro d hd f hf
  obtain ⟨i,j,hi⟩ := rel d hd
  obtain ⟨k,l,hk⟩ := rel f hf
  exact ⟨i-k,j-l,by rw [hi,hk,zpow_sub₀ hq.ne',zpow_sub₀ hr.ne']; field_simp⟩

/-- A single rational generator never suffices at this prime, for either
    of the two prescribed lengths, over all lists of positive denominators. -/
theorem no_cyclic_ratios_538561 {k : ℕ} {ds : List ℕ}
    (ht : (k=5 ∧ ds.length=4) ∨ (k=6 ∧ ds.length=5))
    (hpos : ∀ d ∈ ds, 0 < d) (he : (k:ℚ)/538561 = unitSum ds) :
    ¬ CyclicRatios 538561 ds := by
  intro h
  have hne : ds ≠ [] := by rintro rfl; simp at ht
  have hgp := inProgression_of_cyclicRatios hne hpos h
  have hex := expansion_of_rankOne (rankOne_of_inProgression hgp) he
  have hs := (shape_iff_expansion (by decide)).mpr hex
  rcases ht with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact no_quartet_shape_538561 (h ▸ hs)
  · exact no_quintet_shape_538561 (h ▸ hs)

theorem cyclicRatios_of_two_sizes {p x y : ℕ} {ds : List ℕ} (hx : 0<x) (hy : 0<y)
    (h : ∀ d ∈ ds, strip p d=x ∨ strip p d=y) : CyclicRatios p ds := by
  let q := (y:ℚ)/x
  have hq : 0<q := by dsimp [q]; positivity
  have rel (d : ℕ) (hd : d∈ds) : ∃ i : ℤ, (strip p d:ℚ)=x*q^i := by
    rcases h _ hd with hd|hd
    · exact ⟨0,by simp [hd]⟩
    · exact ⟨1,by simp [q,hd]; field_simp⟩
  refine ⟨q,hq,?_⟩
  intro d hd f hf
  obtain ⟨i,hi⟩ := rel d hd
  obtain ⟨j,hj⟩ := rel f hf
  exact ⟨i-j,by rw [hi,hj,zpow_sub₀ hq.ne']; field_simp⟩

theorem at_least_three_sizes_538561 {k : ℕ} {ds : List ℕ}
    (ht : (k=5 ∧ ds.length=4) ∨ (k=6 ∧ ds.length=5))
    (hpos : ∀ d ∈ ds, 0<d) (he : (k:ℚ)/538561 = unitSum ds) :
    3 ≤ (ds.map (strip 538561)).dedup.length := by
  by_contra! hlt
  apply no_cyclic_ratios_538561 ht hpos he
  let values := (ds.map (strip 538561)).dedup
  have hv (d : ℕ) (hd : d∈ds) : strip 538561 d ∈ values :=
    List.mem_dedup.mpr (List.mem_map_of_mem hd)
  have hp (x : ℕ) (hx : x∈values) : 0<x := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hx)
    exact strip_pos (hpos _ hd)
  change values.length<3 at hlt
  cases hl : values with
  | nil =>
    refine ⟨1,by decide,?_⟩
    intro d hd; have := hv d hd; simp [hl] at this
  | cons x xs =>
    have hx := hp x (by simp [hl])
    cases hxs : xs with
    | nil =>
      apply cyclicRatios_of_two_sizes hx hx
      intro d hd; simpa [hl,hxs] using hv d hd
    | cons y ys =>
      have hy := hp y (by simp [hl,hxs])
      have hys : ys=[] := by
        cases ys <;> simp_all <;> omega
      apply cyclicRatios_of_two_sizes hx hy
      intro d hd; simpa [hl,hxs,hys] using hv d hd

/-- Each length is attained with exactly three stripped sizes. Thus the
    minimum number of rational ratio generators at either target is two. -/
theorem two_generators_attained_538561 (k t : ℕ) (ht : (k=5 ∧ t=4) ∨ (k=6 ∧ t=5)) :
    ∃ ds : List ℕ, ds.length=t ∧ (∀ d ∈ ds, 0<d) ∧ (k:ℚ)/538561 = unitSum ds ∧
      ((ds.map (strip 538561)).dedup).length=3 ∧ TwoGenerators 538561 ds ∧
      ¬ CyclicRatios 538561 ds := by
  rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · let ds : List ℕ := [464076936578,464076936578,110004,5170188]
    have hp : ∀ d ∈ ds, 0<d := by decide
    have he : (5:ℚ)/538561 = unitSum ds := by norm_num [ds,unitSum_cons]
    refine ⟨ds,rfl,hp,he,by decide,?_,no_cyclic_ratios_538561 (Or.inl ⟨rfl,rfl⟩) hp he⟩
    exact twoGenerators_of_three_sizes (x:=861698) (y:=110004) (z:=5170188)
      (by decide) (by decide) (by decide) (by decide)
  · let ds : List ℕ := [269283,269283,269283,9673632682,17720713125898]
    have hp : ∀ d ∈ ds, 0<d := by decide
    have he : (6:ℚ)/538561 = unitSum ds := by norm_num [ds,unitSum_cons]
    refine ⟨ds,rfl,hp,he,by decide,?_,no_cyclic_ratios_538561 (Or.inr ⟨rfl,rfl⟩) hp he⟩
    exact twoGenerators_of_three_sizes (x:=269283) (y:=17962) (z:=32903818)
      (by decide) (by decide) (by decide) (by decide)

#print axioms no_cyclic_ratios_538561
#print axioms two_generators_attained_538561

end ErdosStraus.Geometric



