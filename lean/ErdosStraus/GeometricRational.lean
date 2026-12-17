import ErdosStraus.GeometricIntegral
import ErdosStraus.GeometricSearch

namespace ErdosStraus.Geometric

private theorem one_count {d p : ℕ} (hd : 1<d) (hcp : d.Coprime p)
    {u : Block} (hu : 0<u.size) (hdiv : d ∣ u.weight p) : 2≤u.size := by
  by_contra! h
  rcases u with ⟨f,m⟩
  change 0<f+m at hu; change f+m<2 at h; change d ∣ p*f+m at hdiv
  exfalso
  have hn : ¬d∣1 := by intro ht; have := Nat.le_of_dvd (by decide : 0<1) ht; omega
  rcases (by omega : f=0 ∨ f=1) with hf|hf
  · have hm : m=1 := by omega
    exact hn (by simpa [hf,hm] using hdiv)
  · have hm : m=0 := by omega
    have hdp : d ∣ p*1 := by simpa [hf,hm] using hdiv
    exact hn (hcp.dvd_of_dvd_mul_left hdp)

private theorem two_count_divisor {d p : ℕ} (hcp : d.Coprime p) (hp : p%2=1)
    {u : Block} (hu : u.size=2) (hdiv : d ∣ u.weight p) : d ∣ p+1 := by
  rcases u with ⟨f,m⟩; change f+m=2 at hu; change d ∣ p*f+m at hdiv
  have h2 : 2 ∣ p+1 := by omega
  have hf : f≤2 := by omega
  interval_cases f
  · have hm : m=2 := by omega
    exact (show d∣2 by simpa [hm] using hdiv).trans h2
  · have hm : m=1 := by omega
    simpa [hm] using hdiv
  · have hm : m=0 := by omega
    exact (hcp.dvd_of_dvd_mul_left (show d ∣ p*2 by simpa [hm] using hdiv)).trans h2

/-- When both numerator and denominator of the ratio exceed one, a quartet
    has two entries at either end and no intermediate exponent. -/
theorem nonintegralQuartet_necessary {p a b e : ℕ} (hp : p%10=1) (hb : 1<b) (ha : 1<a)
    (hab : a.Coprime b) (hap : a.Coprime p) (hbp : b.Coprime p)
    (h : ShapeAt 5 p 4 a b e) : 0<e ∧ a^e*b^e ∣ p+1 ∧ 5 ∣ a^e+b^e := by
  obtain ⟨u,s,hu,hs,ht,rfl,hd⟩ := h
  cases s with
  | nil =>
    simp only [count,Nat.add_zero] at ht
    simp only [span, pow_zero, Nat.mul_one, polynomial] at hd
    have hm : u.weight p%5=u.size%5 := by
      unfold Block.weight Block.size
      rw [Nat.add_mod (p*u.free),Nat.mul_mod,show p%5=1 by omega,Nat.one_mul,Nat.mod_mod,←Nat.add_mod]
    rw [ht] at hm; omega
  | cons entry rest =>
    rcases entry with ⟨g,v⟩
    rcases hs with ⟨hg,hv,hs⟩
    have hE : 0 < g+span rest := by omega
    have hdA : a ∣ u.weight p * b^(g+span rest) + a^g * polynomial p a b (v.weight p) rest :=
      (dvd_mul_of_dvd_right (dvd_pow (dvd_mul_right a b) hE.ne') 5).trans hd
    have du : a ∣ u.weight p := (hab.pow_right _).dvd_of_dvd_mul_right
      ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_pow_self _ hg.ne') _)).mpr hdA)
    have u2 := one_count ha hap hu du
    have last : b ∣ finalWeight p (u.weight p) ((g,v)::rest) := by
      obtain ⟨z,hz⟩ := polynomial_end (p:=p) (a:=a) (b:=b) (c:=u.weight p) (s:=(g,v)::rest) ⟨hg,hv,hs⟩
      have hB := (dvd_mul_of_dvd_right (dvd_pow (dvd_mul_left b a) hE.ne') 5).trans hd
      rw [hz] at hB
      exact (hab.symm.pow_right _).dvd_of_dvd_mul_left
        ((Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr hB)
    have hr : rest=[] := by
      by_contra hn
      obtain ⟨w,hw,hw',he⟩ := end_mem (p:=p) (c:=v.weight p) (s:=rest) hs (le_refl _) hn
      change b ∣ finalWeight p (v.weight p) rest at last
      rw [he] at last
      have := one_count hb hbp hw last
      simp only [count] at ht; omega
    subst rest
    change b ∣ v.weight p at last
    have v2 := one_count hb hbp hv last
    simp only [count, Nat.add_zero] at ht
    have hu2 : u.size=2 := by omega
    have hv2 : v.size=2 := by omega
    simp only [span,polynomial,Nat.add_zero,mul_pow] at hd ⊢
    let A := a^g
    let B := b^g
    have hc : A.Coprime B := (hab.pow_left _).pow_right _
    change 5*(A*B) ∣ u.weight p*B + A*v.weight p at hd
    have hA : A ∣ u.weight p := hc.dvd_of_dvd_mul_right
      ((Nat.dvd_add_iff_left (dvd_mul_right A (v.weight p))).mpr
        ((dvd_mul_of_dvd_right (dvd_mul_right A B) 5).trans hd))
    have hB : B ∣ v.weight p := hc.symm.dvd_of_dvd_mul_left
      ((Nat.dvd_add_iff_right (dvd_mul_left B (u.weight p))).mpr
        ((dvd_mul_of_dvd_right (dvd_mul_left B A) 5).trans hd))
    have hU := two_count_divisor (hap.pow_left g) (by omega : p%2=1) hu2 hA
    have hV := two_count_divisor (hbp.pow_left g) (by omega : p%2=1) hv2 hB
    refine ⟨hg,hc.mul_dvd_of_dvd_of_dvd hU hV,?_⟩
    have wMod (w : Block) (hw : w.size=2) : Nat.ModEq 5 (w.weight p) 2 := by
      change (p*w.free+w.marked)%5=2%5
      rw [Nat.add_mod, Nat.mul_mod, show p%5=1 by omega, Nat.one_mul, Nat.mod_mod, ←Nat.add_mod]
      exact congrArg (·%5) hw
    have h₁ := (wMod u hu2).mul_right B
    have h₂ := (wMod v hv2).mul_left A
    have h5 := (dvd_mul_right 5 (A*B)).trans hd
    change _%5=_%5 at h₁ h₂
    change 5 ∣ A+B
    omega

end ErdosStraus.Geometric


