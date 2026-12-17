import ErdosStraus.GeometricRealization

namespace ErdosStraus.Geometric

/-- A prime congruent to two modulo three divides at least one of the
    five prescribed cofactors. -/
def SixCofactorTest (p : ℕ) : Prop :=
  ∃ l : ℕ, l.Prime ∧ l%3=2 ∧
    (l ∣ (p+1)/2 ∨ l ∣ (p+2)/3 ∨ l ∣ (2*p+1)/3 ∨
     l ∣ (p+3)/4 ∨ l ∣ (3*p+1)/4)

private theorem quotient_residues {l d M : ℕ} (hl : l%3=2) (hd : M=l*d)
    (ho : M%2=1) (hm : M%3=1) : l%2=1 ∧ d%2=1 ∧ d%3=2 := by
  rw [hd,Nat.mul_mod] at ho hm
  rw [hl] at hm
  have h₁ : l%2=0 ∨ l%2=1 := by omega
  rcases h₁ with h₁|h₁ <;> simp_all <;> omega

private theorem single_step {p a b : ℕ} (u v : Block)
    (hu : 0<u.size) (hv : 0<v.size) (hc : u.size+v.size=5)
    (hd : 6*(a*b) ∣ u.weight p*b + a*v.weight p) : ShapeAt 6 p 5 a b 1 :=
  ⟨u,[(1,v)],hu,⟨by decide,hv,trivial⟩,by simpa [count] using hc,rfl,
    by simpa [polynomial,span] using hd⟩

private theorem integral_six {p l M : ℕ} (hp : p.Prime) (h4 : (4*l).Coprime p)
    (hl : l.Prime) (hr : l%3=2) (ho : M%2=1) (hm : M%3=1) (hd : l∣M)
    (u : Block) (hu : u.size=4) (hw : u.weight p=4*M) : CyclicEgyptian 6 p 5 := by
  obtain ⟨d,he⟩ := hd
  have hq := quotient_residues hr he ho hm
  have hdiv : 6 ∣ d+1 := by omega
  obtain ⟨m,heq⟩ := hdiv
  have hpos := hl.pos
  apply primitiveShape_to_cyclicEgyptian (a:=4*l) (b:=1) (e:=1) hp (by decide)
    (by decide) (by omega) (by simp) h4 (by simp)
  apply single_step u ⟨0,1⟩ (by omega) (by decide) (by change u.size+1=5; omega)
  use m
  simp only [Block.weight, Nat.mul_zero,Nat.zero_add,Nat.mul_one]
  change u.weight p + 4*l = 6*(4*l)*m
  rw [hw,he]
  calc
    _ = 4*l*(d+1) := by ring
    _ = _ := by rw [heq]; ring

private theorem rational_six {p l M : ℕ} (hp : p.Prime) (hp720 : p%720=1)
    (h3 : (3*l).Coprime p) (h2 : Nat.Coprime 2 p) (hl : l.Prime)
    (hr : l%3=2) (ho : M%2=1) (hm : M%3=1) (hd : l∣M)
    (u : Block) (hu : u.size=3) (hw : u.weight p=3*M) : CyclicEgyptian 6 p 5 := by
  obtain ⟨d,he⟩ := hd
  obtain ⟨hlodd,hdodd,hres⟩ := quotient_residues hr he ho hm
  have hdiv : 12 ∣ 2*d+p+1 := by omega
  obtain ⟨m,heq⟩ := hdiv
  have hpos := hl.pos
  have hc : (3*l).Coprime 2 := Nat.coprime_two_right.mpr (by exact Nat.odd_iff.mpr (by omega))
  apply primitiveShape_to_cyclicEgyptian (a:=3*l) (b:=2) (e:=1) hp (by decide)
    (by decide) (by omega) hc h3 h2
  apply single_step u ⟨1,1⟩ (by omega) (by decide) (by change u.size+2=5; omega)
  use m
  change u.weight p*2+3*l*(p*1+1)=6*(3*l*2)*m
  rw [hw,he]
  calc
    _ = 3*l*(2*d+p+1) := by ring
    _ = _ := by rw [heq]; ring

theorem six_cyclic_of_cofactor {p : ℕ} (hp : p.Prime) (hm : p%720=1)
    (h : SixCofactorTest p) : CyclicEgyptian 6 p 5 := by
  obtain ⟨l,hl,hr,hd⟩ := h
  have hp2 := hp.two_le
  have hlp : l<p := by
    rcases hd with h|h|h|h|h <;> have := Nat.le_of_dvd (by omega) h <;> omega
  have hlc : l.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le.mpr hlp) (Nat.le_of_dvd hl.pos h))).symm
  have hpc (n : ℕ) (hn : 0<n) (hlt : n<p) : n.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le.mpr hlt) (Nat.le_of_dvd hn h))).symm
  have h4 := (hpc 4 (by decide) (by omega)).mul_left hlc
  have h3 := (hpc 3 (by decide) (by omega)).mul_left hlc
  have h2 := hpc 2 (by decide) (by omega)
  rcases hd with h|h|h|h|h
  · exact integral_six hp h4 hl hr (by omega) (by omega) h ⟨2,2⟩ rfl (by change p*2+2=_; omega)
  · exact rational_six hp hm h3 h2 hl hr (by omega) (by omega) h ⟨1,2⟩ rfl (by change p*1+2=_; omega)
  · exact rational_six hp hm h3 h2 hl hr (by omega) (by omega) h ⟨2,1⟩ rfl (by change p*2+1=_; omega)
  · exact integral_six hp h4 hl hr (by omega) (by omega) h ⟨1,3⟩ rfl (by change p*1+3=_; omega)
  · exact integral_six hp h4 hl hr (by omega) (by omega) h ⟨3,1⟩ rfl (by change p*3+1=_; omega)

end ErdosStraus.Geometric

