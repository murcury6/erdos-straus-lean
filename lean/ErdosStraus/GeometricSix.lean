import ErdosStraus.GeometricSixMod
import ErdosStraus.GeometricSixEnds
import ErdosStraus.GeometricSixPositive
import ErdosStraus.GeometricPrimitive

namespace ErdosStraus.Geometric

private theorem last_size_eq (u : Block) (s : Steps) :
    (SixMod.sizes s).getLastD u.size = (lastBlock u s).size := by
  induction s generalizing u with
  | nil => rfl
  | cons x s ih =>
    rcases x with ⟨g,v⟩
    simp only [SixMod.sizes, lastBlock, List.getLastD_cons]
    exact ih v

private theorem six_shape_impossible {p a b e : ℕ} (hp : p%720=1)
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (hap : a.Coprime p) (hbp : b.Coprime p)
    (hh : AllPrimeFactorsOne 24 ((p+1)/2))
    (hu' : AllPrimeFactorsOne 3 ((p+2)/3)) (hv' : AllPrimeFactorsOne 3 ((2*p+1)/3))
    (hw' : AllPrimeFactorsOne 3 ((p+3)/4)) (hz' : AllPrimeFactorsOne 3 ((3*p+1)/4))
    (h : ShapeAt 6 p 5 a b e) : False := by
  obtain ⟨u,s,hu,hs,ht,rfl,hd⟩ := h
  cases s with
  | nil =>
    simp only [span,pow_zero,Nat.mul_one,polynomial] at hd
    simp only [count,Nat.add_zero] at ht
    have hw : u.weight p%6=u.size%6 := by
      unfold Block.weight Block.size
      simp [Nat.add_mod, Nat.mul_mod, show p%6=1 by omega]
    rw [ht] at hw
    omega
  | cons x s =>
    rcases x with ⟨g,v⟩
    obtain ⟨hg,hv,hs⟩ := hs
    have hs' : valid ((g,v)::s) := ⟨hg,hv,hs⟩
    have he : 0 < g+span s := by omega
    have hA : a ∣ u.weight p * b^(g+span s) + a^g * polynomial p a b (v.weight p) s :=
      (dvd_mul_of_dvd_right (dvd_pow (dvd_mul_right a b) he.ne') 6).trans hd
    have hfirst : a ∣ u.weight p := (hab.pow_right _).dvd_of_dvd_mul_right
      ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_pow_self _ hg.ne') _)).mpr hA)
    obtain ⟨z,hz⟩ := polynomial_end (p:=p) (a:=a) (b:=b) (c:=u.weight p) hs'
    have hB := (dvd_mul_of_dvd_right (dvd_pow (dvd_mul_left b a) he.ne') 6).trans hd
    rw [hz,lastWeight] at hB
    have hlast : b ∣ (lastBlock v s).weight p :=
      (hab.symm.pow_right _).dvd_of_dvd_mul_left
        ((Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr hB)
    have bounds := lastSize v s hv hs
    have ht' : u.size + (v.size + count s) = 5 := ht
    apply SixMod.impossible (by omega : p%144=1) hab u ((g,v)::s) hu hs' ht _ _ hd
    · exact six_endpoint_ok u hp ha hap hfirst hu (by omega) hh hu' hv' hw' hz'
    · rw [last_size_eq]
      change EndpointOK (lastBlock v s).size b
      exact six_endpoint_ok (lastBlock v s) hp hb hbp hlast bounds.1 (by omega) hh hu' hv' hw' hz'

/-- The pointwise five-term classification under the stated condition on (p+1)/2. -/
theorem six_cyclic_iff_cofactor {p : ℕ} (hp : p.Prime) (hm : p%720=1)
    (hh : AllPrimeFactorsOne 24 ((p+1)/2)) :
    CyclicEgyptian 6 p 5 ↔ SixCofactorTest p := by
  refine ⟨?_, six_cyclic_of_cofactor hp hm⟩
  rintro ⟨ds,hlen,hpos,heq,hcyc⟩
  by_contra hn
  have exclude (d : ℕ) (hres : d%3=1)
      (includeDivisor : ∀ l, l ∣ d → l∣(p+1)/2 ∨ l∣(p+2)/3 ∨ l∣(2*p+1)/3 ∨
        l∣(p+3)/4 ∨ l∣(3*p+1)/4) : AllPrimeFactorsOne 3 d := by
    intro l hl hd
    have hnot : l%3≠2 := fun h => hn ⟨l,hl,h,includeDivisor l hd⟩
    have hzero : l%3≠0 := by
      intro h
      have := (Nat.dvd_of_mod_eq_zero h).trans hd
      omega
    omega
  have hnpos := hp.one_lt
  have hlarge : 5<p := by omega
  have hne : ds≠[] := by rintro rfl; simp at hlen
  have hr := rankOne_of_inProgression (inProgression_of_cyclicRatios hne hpos hcyc)
  obtain ⟨a,b,e,hb,hab,hcop,hap,hbp,hshape⟩ :=
    primitiveShape_of_rankOne hp (by omega) (by omega) hr heq
  rw [hlen] at hshape
  apply six_shape_impossible hm (by omega) hb hcop hap hbp hh _ _ _ _ hshape
  · exact exclude _ (by omega) (fun _ h => Or.inr (Or.inl h))
  · exact exclude _ (by omega) (fun _ h => Or.inr (Or.inr (Or.inl h)))
  · exact exclude _ (by omega) (fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact exclude _ (by omega) (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h))))

end ErdosStraus.Geometric
