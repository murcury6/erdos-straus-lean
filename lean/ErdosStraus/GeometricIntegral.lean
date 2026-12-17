import ErdosStraus.GeometricCriteria

namespace ErdosStraus.Geometric

private theorem smallCoefficient {p c : ℕ} (hp : p%5=1) (hc : c=1 ∨ c=p) : c%5=1 := by
  rcases hc with rfl|rfl <;> omega

private theorem mul_residue {c z : ℕ} (hc : c%5=1) : (c*z)%5=z%5 := by
  rw [Nat.mul_mod, hc, Nat.one_mul, Nat.mod_mod]

private theorem minus_one_pow {q : ℕ} (hq : q%5=4) (e : ℕ) :
    q^e%5=1 ∨ q^e%5=4 := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, Nat.mul_mod, hq]; rcases ih with h|h <;> rw [h] <;> decide

/-- Arithmetic of the three entries equal to one. -/
private theorem lastRows {p q e A : ℕ} (he : 0<e) (hA : A=p+2 ∨ A=2*p+1)
    (hd : q^e ∣ A) (hr : q^e%5=2) : IntegralBaseRow p q := by
  have hd' : q ∣ A := (dvd_pow_self q he.ne').trans hd
  have forbidden (h : q%5=0 ∨ q%5=1 ∨ q%5=4) : False := by
    rcases h with h|h|h
    · rw [Nat.pow_mod, h, zero_pow he.ne'] at hr; contradiction
    · rw [Nat.pow_mod, h, one_pow] at hr; contradiction
    · have := minus_one_pow h e; omega
  have qr : q%5=2 ∨ q%5=3 := by by_contra! h; exact forbidden (by omega)
  rcases qr with hq|hq
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hq,?_⟩)))
    rcases hA with rfl|rfl <;> tauto
  · have he3 : 3 ≤ e := by
      by_contra! h
      interval_cases e <;> norm_num [Nat.pow_mod, hq] at hr
    have hd3 : q^3 ∣ A := (pow_dvd_pow q he3).trans hd
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hq,?_⟩)))
    rcases hA with rfl|rfl <;> tauto

/-- Arithmetic of the two entries equal to one. -/
private theorem firstRows {p q i e c d : ℕ} (hp : p%5=1) (hi : 0 < i) (hie : i ≤ e)
    (hc : c=1 ∨ c=p) (hd : d=1 ∨ d=p)
    (hdiv : 5*q^e ∣ p+1+c*q^i+d*q^e) : IntegralBaseRow p q := by
  let N := p+1+c*q^i+d*q^e
  have hE : q^e ∣ N := (dvd_mul_left _ _).trans hdiv
  have h5 : 5 ∣ N := (dvd_mul_right _ _).trans hdiv
  have hiq : q^i ∣ p+1 := by
    have h₁ : q^i ∣ N := (pow_dvd_pow q hie).trans hE
    have h₂ := dvd_mul_left (q^i) c
    have h₃ : q^i ∣ d*q^e := (pow_dvd_pow q hie).trans (dvd_mul_left _ _)
    exact (Nat.dvd_add_iff_left h₂).mpr ((Nat.dvd_add_iff_left h₃).mpr h₁)
  have hq1 : q ∣ p+1 := (dvd_pow_self q hi.ne').trans hiq
  have he : 0<e := by omega
  have hm1 := mul_residue (z:=q^i) (smallCoefficient hp hc)
  have hm2 := mul_residue (z:=q^e) (smallCoefficient hp hd)
  dsimp [N] at h5
  have hq0 : q%5≠0 := by
    intro h
    have h0 (j : ℕ) (hj : 0<j) : q^j%5=0 := by rw [Nat.pow_mod,h,zero_pow hj.ne']; decide
    have := h0 i hi; have := h0 e he; omega
  have hqnot1 : q%5≠1 := by
    intro h
    have h1 (j : ℕ) : q^j%5=1 := by rw [Nat.pow_mod,h,one_pow]; decide
    have := h1 i; have := h1 e; omega
  by_cases hq4 : q%5=4
  · exact Or.inl ⟨hq4,hq1⟩
  have qr : q%5=2 ∨ q%5=3 := by omega
  by_cases hq2 : q^2 ∣ p+1
  · exact Or.inr (Or.inl ⟨qr,hq2⟩)
  have hi1 : i=1 := by
    by_contra h
    exact hq2 ((pow_dvd_pow q (by omega : 2 ≤ i)).trans hiq)
  subst i
  simp only [pow_one] at hm1 h5 hE
  rcases qr with hq|hq
  · have hres : q^e%5=1 := by omega
    have he4 : 4≤e := by
      by_contra! h
      interval_cases e <;> norm_num [Nat.pow_mod,hq] at hres
    have h₁ : q^e ∣ p+1+c*q := by
      apply (Nat.dvd_add_iff_left (dvd_mul_left (q^e) d)).mpr
      simpa [N] using hE
    have h₄ := (pow_dvd_pow q he4).trans h₁
    refine Or.inr (Or.inr (Or.inl ⟨hq,?_⟩))
    rcases hc with rfl|rfl
    · exact Or.inl (by simpa using h₄)
    · exact Or.inr h₄
  · have hz : 5 ∣ q^e := by omega
    have hq5 : ¬ 5 ∣ q := by omega
    exact False.elim (hq5 ((by decide : Nat.Prime 5).dvd_of_dvd_pow hz))

private theorem count_zero {s : Steps} (h : valid s) (hc : count s = 0) : s=[] := by
  cases s with
  | nil => rfl
  | cons entry rest =>
    rcases entry with ⟨g,v⟩; rcases h with ⟨_,hv,_⟩; simp only [count] at hc; omega

private theorem oneWeight {p : ℕ} {v : Block} (hv : v.size=1) :
    v.weight p=1 ∨ v.weight p=p := by
  rcases v with ⟨f,m⟩
  change f+m=1 at hv
  change p*f+m=1 ∨ p*f+m=p
  have hf : f≤1 := by omega
  interval_cases f <;> simp_all

private theorem twoWeights {p : ℕ} {v : Block} (hv : v.size=2) :
    ∃ c d, (c=1 ∨ c=p) ∧ (d=1 ∨ d=p) ∧ v.weight p=c+d := by
  rcases v with ⟨f,m⟩
  change f+m=2 at hv
  change ∃ c d, (c=1 ∨ c=p) ∧ (d=1 ∨ d=p) ∧ p*f+m=c+d
  have hf : f≤2 := by omega
  interval_cases f
  · exact ⟨1,1,Or.inl rfl,Or.inl rfl,by simp_all⟩
  · exact ⟨1,p,Or.inl rfl,Or.inr rfl,by simp; omega⟩
  · exact ⟨p,p,Or.inr rfl,Or.inr rfl,by omega⟩

private theorem block_mod {p : ℕ} (hp : p%5=1) (u : Block) :
    u.weight p %5 = u.size%5 := by
  unfold Block.weight Block.size
  rw [Nat.add_mod (p*u.free), Nat.mul_mod, hp, Nat.one_mul, Nat.mod_mod, ←Nat.add_mod]

/-- Necessity for every integral base above five coprime to the target.
    A prime target and a primitive normalized shape give this coprimality. -/
theorem integralBaseRows_necessary {p q e : ℕ} (hp : p%5=1) (hq : 5<q)
    (hcop : q.Coprime p) (h : IntegralShape 5 p 4 q e) : IntegralBaseRow p q := by
  obtain ⟨u,s,hu,hs,ht,rfl,hd⟩ := h
  cases s with
  | nil =>
    simp only [span, count, Nat.add_zero, pow_zero, Nat.mul_one, polynomial] at ht hd
    have hm := block_mod hp u; rw [ht] at hm; omega
  | cons entry rest =>
    rcases entry with ⟨g,v⟩
    rcases hs with ⟨hg,hv,hs⟩
    have H := hd
    simp only [span, polynomial, one_pow, Nat.mul_one] at H
    have dw : q^g ∣ u.weight p := by
      have dE : q^g ∣ 5*q^(g+span rest) :=
        (pow_dvd_pow q (by omega : g≤g+span rest)).trans (dvd_mul_left _ _)
      exact (Nat.dvd_add_iff_left (dvd_mul_right (q^g) _)).mpr (dE.trans H)
    have dq := (dvd_pow_self q hg.ne').trans dw
    simp only [count] at ht
    have hf : 0<u.free := by
      by_contra! z
      have z' : u.free=0 := by omega
      have dd : q ∣ u.marked := by simpa [Block.weight,z'] using dq
      unfold Block.size at hu ht
      have := Nat.le_of_dvd (by omega : 0<u.marked) dd
      omega
    have hm : 0<u.marked := by
      by_contra! z
      have z' : u.marked=0 := by omega
      have dd : q ∣ p*u.free := by simpa [Block.weight,z'] using dq
      have := Nat.le_of_dvd hf (hcop.dvd_of_dvd_mul_left dd)
      unfold Block.size at hu ht; omega
    have hlen : 2≤u.size := by unfold Block.size; omega
    have mixed (h2 : u.size=2) : u.weight p=p+1 := by
      unfold Block.size at h2
      have f : u.free=1 := by omega
      have m : u.marked=1 := by omega
      simp [Block.weight,f,m]
    cases rest with
    | nil =>
      simp only [count,span,polynomial,Nat.add_zero] at ht H
      by_cases h2 : u.size=2
      · obtain ⟨c,d,hc,hd',he⟩ := twoWeights (p:=p) (v:=v) (by omega)
        rw [mixed h2,he] at H
        apply firstRows hp hg (le_refl _) hc hd'
        convert H using 1; ring
      · have h3 : u.size=3 := by omega
        have hmA : u.weight p=p+2 ∨ u.weight p=2*p+1 := by
          unfold Block.size at h3
          unfold Block.weight
          rcases (by omega : u.free=1 ∨ u.free=2) with f|f <;> rw [f] <;> omega
        have hB := oneWeight (p:=p) (v:=v) (by omega)
        have h5 : 5 ∣ u.weight p + q^g * v.weight p := (dvd_mul_right _ _).trans H
        have hr := mul_residue (z:=q^g) (smallCoefficient hp hB)
        rw [mul_comm (v.weight p)] at hr
        have hA := block_mod hp u; rw [h3] at hA
        exact lastRows hg hmA dw (by omega)
    | cons entry tail =>
      rcases entry with ⟨j,w⟩
      rcases hs with ⟨hj,hw,hs⟩
      simp only [count] at ht
      have tz := count_zero hs (by omega); subst tail
      have h2 : u.size=2 := by simp [count] at ht; omega
      have v1 : v.size=1 := by simp [count] at ht; omega
      have w1 : w.size=1 := by simp [count] at ht; omega
      apply firstRows hp hg (by omega : g≤g+j) (oneWeight v1) (oneWeight w1)
      simp only [span,polynomial,Nat.add_zero,one_pow,Nat.mul_one,mixed h2,pow_add] at H ⊢
      convert H using 1; ring

/-- Exact integral-base arithmetic criterion, including the uniform bound four. -/
theorem integralBaseRows_iff {p q : ℕ} (hp : p%5=1) (hq : 5<q) (hc : q.Coprime p) :
    (∃ e, IntegralShape 5 p 4 q e) ↔ IntegralBaseRow p q := by
  constructor
  · rintro ⟨e,he⟩; exact integralBaseRows_necessary hp hq hc he
  · intro h; obtain ⟨e,_,he⟩ := integralBaseRows_sufficient hp h; exact ⟨e,he⟩
end ErdosStraus.Geometric




