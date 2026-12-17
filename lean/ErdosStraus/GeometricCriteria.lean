import ErdosStraus.GeometricShape

namespace ErdosStraus.Geometric

/-- Five pointwise alternatives for a prescribed integral ratio base. -/
def IntegralBaseRow (p q : ℕ) : Prop :=
  (q % 5 = 4 ∧ q ∣ p+1) ∨
  ((q % 5 = 2 ∨ q % 5 = 3) ∧ q^2 ∣ p+1) ∨
  (q % 5 = 2 ∧ (q^4 ∣ p+1+q ∨ q^4 ∣ p+1+p*q)) ∨
  (q % 5 = 2 ∧ (q ∣ p+2 ∨ q ∣ 2*p+1)) ∨
  (q % 5 = 3 ∧ (q^3 ∣ p+2 ∨ q^3 ∣ 2*p+1))

/-- The exponent of the largest entry is recorded for a fixed base q. -/
def IntegralShape (k p t q e : ℕ) : Prop :=
  ∃ first : Block, ∃ s : Steps, 0 < first.size ∧ valid s ∧
    first.size + count s = t ∧ span s = e ∧
    k*q^e ∣ polynomial p q 1 (first.weight p) s

theorem IntegralShape.toShape {k p t q e : ℕ} (hq : 1 < q)
    (h : IntegralShape k p t q e) : Shape k p t := by
  obtain ⟨u,s,hu,hs,ht,he,hd⟩ := h
  exact ⟨q,1,u,s,by decide,hq,by simp,hu,hs,ht,by simpa [he] using hd⟩

private theorem coprime5 {q : ℕ} (h : q%5 ≠ 0) (e : ℕ) : Nat.Coprime 5 (q^e) := by
  exact ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by omega)).pow_right _

private theorem oneStep {p q e : ℕ} (he : 0 < e) (A B : Block)
    (ha : 0 < A.size) (hb : 0 < B.size) (hc : A.size + B.size = 4)
    (hcop : Nat.Coprime 5 (q^e)) (hd : q^e ∣ A.weight p)
    (h5 : 5 ∣ A.weight p + q^e * B.weight p) : IntegralShape 5 p 4 q e := by
  refine ⟨A, [(e,B)], ha, ⟨he,hb,trivial⟩, by simpa [count] using hc, by simp [span], ?_⟩
  simp only [polynomial, span, Nat.add_zero, one_pow, Nat.mul_one]
  exact hcop.mul_dvd_of_dvd_of_dvd h5 (dvd_add hd (dvd_mul_right _ _))

private theorem twoOnes {p q e : ℕ} (hp : p%5=1) (he : 0<e)
    (hcop : Nat.Coprime 5 (q^e)) (hd : q^e ∣ p+1) (hr : q^e%5=4) :
    IntegralShape 5 p 4 q e := by
  apply oneStep he ⟨1,1⟩ ⟨0,2⟩ (by decide) (by decide) (by decide) hcop
  · simpa [Block.weight] using hd
  · simp [Block.weight]; omega

private theorem threeOnes {p q e : ℕ} (hp : p%5=1) (he : 0<e)
    (hcop : Nat.Coprime 5 (q^e)) (hd : q^e ∣ p+2 ∨ q^e ∣ 2*p+1) (hr : q^e%5=2) :
    IntegralShape 5 p 4 q e := by
  rcases hd with h|h
  · apply oneStep he ⟨1,2⟩ ⟨0,1⟩ (by decide) (by decide) (by decide) hcop
    · simpa [Block.weight] using h
    · simp [Block.weight]; omega
  · apply oneStep he ⟨2,1⟩ ⟨0,1⟩ (by decide) (by decide) (by decide) hcop
    · simpa [Block.weight, mul_comm] using h
    · simp [Block.weight]; omega

private theorem quarticRow {p q : ℕ} (hp : p%5=1) (hq : q%5=2)
    (hd : q^4 ∣ p+1+q ∨ q^4 ∣ p+1+p*q) : IntegralShape 5 p 4 q 4 := by
  have build (u : Block) (hu : u.size = 1) (hd' : q^4 ∣ p+1+q*u.weight p)
      (hm : (q*u.weight p)%5=2) : IntegralShape 5 p 4 q 4 := by
    refine ⟨⟨1,1⟩, [(1,u),(3,⟨0,1⟩)], by decide, ?_, ?_, rfl, ?_⟩
    · simp [valid, Block.size]; unfold Block.size at hu; omega
    · simp [count, Block.size]; unfold Block.size at hu; omega
    · simp only [polynomial, span, one_pow, Nat.mul_one, pow_one, Block.weight,
        Nat.mul_zero, Nat.zero_add]
      rw [show p+1+q*(p*u.free+u.marked+q^3) = (p+1+q*u.weight p)+q^4 by
        unfold Block.weight; ring]
      have h4 : q^4%5=1 := by rw [Nat.pow_mod, hq]
      apply (coprime5 (by omega : q%5≠0) 4).mul_dvd_of_dvd_of_dvd
      · omega
      · exact dvd_add hd' (dvd_refl _)
  rcases hd with h|h
  · exact build ⟨0,1⟩ rfl (by simpa [Block.weight] using h) (by simpa [Block.weight] using hq)
  · apply build ⟨1,0⟩ rfl (by simpa [Block.weight, Nat.mul_comm] using h)
    simp [Block.weight, Nat.mul_mod, hp, hq]

/-- All five arithmetic tests produce a quartet with the prescribed base and
    with no exponent above four. Primality is unnecessary for construction. -/
theorem integralBaseRows_sufficient {p q : ℕ} (hp : p%5=1) (row : IntegralBaseRow p q) :
    ∃ e ≤ 4, IntegralShape 5 p 4 q e := by
  rcases row with ⟨hr,hd⟩ | ⟨hr,hd⟩ | ⟨hr,hd⟩ | ⟨hr,hd⟩ | ⟨hr,hd⟩
  · exact ⟨1,by decide,twoOnes hp (by decide) (coprime5 (by omega) 1)
      (by simpa using hd) (by simpa using hr)⟩
  · refine ⟨2,by decide,twoOnes hp (by decide) (coprime5 (by omega) 2) hd ?_⟩
    rcases hr with hr|hr <;> rw [Nat.pow_mod, hr]
  · exact ⟨4,by decide,quarticRow hp hr hd⟩
  · exact ⟨1,by decide,threeOnes hp (by decide) (coprime5 (by omega) 1)
      (by simpa using hd) (by simpa using hr)⟩
  · refine ⟨3,by decide,threeOnes hp (by decide) (coprime5 (by omega) 3) hd ?_⟩
    rw [Nat.pow_mod,hr]

/-- Use one entry A and one B on either side of the partition. -/
theorem twoDivisor_shapeAt {p A B : ℕ} (hd : A*B ∣ p+1) (hs : 5 ∣ A+B) : ShapeAt 5 p 4 A B 1 := by
  refine ⟨⟨1,1⟩, [(1,⟨1,1⟩)],by decide,by simp [valid,Block.size],by decide,rfl,?_⟩
  obtain ⟨w,hw⟩ := hd
  obtain ⟨z,hz⟩ := hs
  simp only [span,polynomial,Block.weight,Nat.mul_one, Nat.add_zero,pow_one]
  refine ⟨w*z,?_⟩
  calc
    (p+1)*B + A*(p+1) = (p+1)*(A+B) := by ring
    _ = _ := by rw [hw,hz]; ring

theorem twoDivisor_quartet {p A B : ℕ} (hb : 0 < B) (hba : B < A)
    (hc : A.Coprime B) (hd : A*B ∣ p+1) (hs : 5 ∣ A+B) : Shape 5 p 4 :=
  (twoDivisor_shapeAt hd hs).toShape hb hba hc

/-- Four entries at the lower exponent and one entry at the upper exponent. -/
theorem six_fourLow_shapeAt {p l t : ℕ} (ht : t%6=5)
    (u : Block) (hu : u.size = 4) (heq : u.weight p = 4*l*t) : ShapeAt 6 p 5 (4*l) 1 1 := by
  refine ⟨u,[(1,⟨0,1⟩)],by omega,
    by simp [valid, Block.size],by simp [count, hu]; rfl,rfl,?_⟩
  simp only [span, polynomial, Nat.add_zero, pow_one, Nat.mul_one, heq]
  change 6*(4*l) ∣ 4*l*t + 4*l*(p*0+1)
  have h : 6 ∣ t+1 := by omega
  obtain ⟨w,hw⟩ := h
  exact ⟨w, by calc
    _ = 4*l*(t+1) := by ring
    _ = _ := by rw [hw]; ring⟩

/-- For a factor of (p+2)/3 or (2p+1)/3 use ratio (3l)/2. -/
theorem six_threeLow_shapeAt {p l t : ℕ} (ht : t%6=5) (hp : p%12=1)
    (u : Block) (hu : u.size = 3) (heq : u.weight p = 3*l*t) : ShapeAt 6 p 5 (3*l) 2 1 := by
  refine ⟨u,[(1,⟨1,1⟩)],by omega,
    by simp [valid, Block.size],by simp [count, hu]; rfl,rfl,?_⟩
  simp only [span, polynomial, Nat.add_zero, pow_one, heq]; change 6*(3*l*2) ∣ 3*l*t*2 + 3*l*(p*1+1)
  have h : 12 ∣ 2*t+p+1 := by omega
  obtain ⟨w,hw⟩ := h
  refine ⟨w,?_⟩
  calc
    _ = 3*l*(2*t+p+1) := by ring
    _ = _ := by rw [hw]; ring

/-- A divisor congruent to 5 modulo 6 of any of the five odd cofactors
    gives a one-ratio quintet. This includes every prime factor 2 mod 3. -/
theorem six_cofactor_shapeAt (x l : ℕ) (hl : l%6=5)
    (h : l ∣ 360*x+1 ∨ l ∣ 240*x+1 ∨ l ∣ 480*x+1 ∨
      l ∣ 180*x+1 ∨ l ∣ 540*x+1) : ShapeAt 6 (720*x+1) 5 (4*l) 1 1 ∨ ShapeAt 6 (720*x+1) 5 (3*l) 2 1 := by
  have partner {a t : ℕ} (h1 : a%6=1) (h2 : a=l*t) : t%6=5 := by
    have h := Nat.mul_mod l t 6
    rw [hl, ←h2, h1] at h
    omega
  have hp : (720*x+1)%12=1 := by omega
  rcases h with ⟨t,ht⟩|⟨t,ht⟩|⟨t,ht⟩|⟨t,ht⟩|⟨t,ht⟩
  · left; apply six_fourLow_shapeAt (partner (by omega) ht) ⟨2,2⟩ rfl
    unfold Block.weight; nlinarith [ht]
  · right; apply six_threeLow_shapeAt (partner (by omega) ht) hp ⟨1,2⟩ rfl
    unfold Block.weight; nlinarith [ht]
  · right; apply six_threeLow_shapeAt (partner (by omega) ht) hp ⟨2,1⟩ rfl
    unfold Block.weight; nlinarith [ht]
  · left; apply six_fourLow_shapeAt (partner (by omega) ht) ⟨1,3⟩ rfl
    unfold Block.weight; nlinarith [ht]
  · left; apply six_fourLow_shapeAt (partner (by omega) ht) ⟨3,1⟩ rfl
    unfold Block.weight; nlinarith [ht]
theorem six_cofactor_sufficient (x l : ℕ) (hl : l%6=5)
    (h : l ∣ 360*x+1 ∨ l ∣ 240*x+1 ∨ l ∣ 480*x+1 ∨ l ∣ 180*x+1 ∨ l ∣ 540*x+1) :
    Shape 6 (720*x+1) 5 := by
  rcases six_cofactor_shapeAt x l hl h with h|h
  · exact h.toShape (by decide) (by omega) (by simp)
  · apply h.toShape (by decide) (by omega)
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]; omega

private theorem shape_of_row {p q : ℕ} (hp : p%5=1) (hq : 1<q)
    (h : IntegralBaseRow p q) : Shape 5 p 4 := by
  obtain ⟨_,_,hs⟩ := integralBaseRows_sufficient hp h
  exact hs.toShape hq

/-- A nonidentity factor modulo five of any of h,u,v gives a single-base
    quartet. The proof uses composite bases as well as prime bases. -/
theorem five_cofactor_construction (x l : ℕ) (hl : l%5≠1)
    (h : l ∣ 360*x+1 ∨ l ∣ 240*x+1 ∨ l ∣ 480*x+1) {P : Prop}
    (integral : ∀ {q}, 1<q → IntegralBaseRow (720*x+1) q → P)
    (pair : ∀ {A B}, 0<B → B<A → Nat.Coprime A B → A*B ∣ (720*x+1)+1 → 5 ∣ A+B → P) : P := by
  have hp : (720*x+1)%5=1 := by omega
  have factor {d t : ℕ} (hd : d%5=1) (hdt : d=l*t) :
      (l%5=2 ∧ t%5=3) ∨ (l%5=3 ∧ t%5=2) ∨ (l%5=4 ∧ t%5=4) := by
    have hm := Nat.mul_mod l t 5
    rw [← hdt, hd] at hm
    have hb := Nat.mod_lt l (by decide : 0<5)
    interval_cases (l%5) <;> omega
  have odd {d t : ℕ} (hd : d%2=1) (hdt : d=l*t) : l%2=1 ∧ t%2=1 := by
    have hm := Nat.mul_mod l t 2
    rw [←hdt,hd] at hm
    have hb := Nat.mod_lt l (by decide : 0<2)
    interval_cases (l%2) <;> omega
  have two {a b : ℕ} (ha : a%5=3) (ho : a%2=1) (hab : 360*x+1=a*b) :
      P := by
    apply pair (B:=2) (A:=a) (by decide) (by omega)
    · rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]; omega
    · exact ⟨b, by nlinarith [hab]⟩
    · omega
  rcases h with ⟨t,ht⟩|h
  · have hod := odd (by omega) ht
    rcases factor (by omega) ht with ⟨_,hr⟩|⟨hr,_⟩|⟨hr,_⟩
    · exact two (b:=l) hr hod.2 (by rw [ht,mul_comm l t])
    · exact two hr hod.1 ht
    · apply integral (by omega : 1<l) (Or.inl ⟨hr,?_⟩)
      exact ⟨2*t,by nlinarith [ht]⟩
  · have shifted (d : ℕ) (h5 : d%5=1) (hdiv : l ∣ d)
        (hshift : 3*d=720*x+1+2 ∨ 3*d=2*(720*x+1)+1) : P := by
      obtain ⟨t,ht⟩ := hdiv
      have use (q : ℕ) (hq : q%5=2) (hd : q ∣ 3*d) : P := by
        apply integral (by omega : 1<q)
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hq,?_⟩)))
        rcases hshift with he|he
        · exact Or.inl (he ▸ hd)
        · exact Or.inr (he ▸ hd)
      rcases factor h5 ht with ⟨hr,_⟩|⟨_,hr⟩|⟨hr,_⟩
      · exact use l hr ⟨3*t,by rw [ht]; ring⟩
      · exact use t hr ⟨3*l,by rw [ht]; ring⟩
      · exact use (3*l) (by omega) ⟨t,by rw [ht]; ring⟩
    rcases h with h|h
    · exact shifted _ (by omega) h (Or.inl (by omega))
    · exact shifted _ (by omega) h (Or.inr (by omega))

theorem five_cofactor_sufficient (x l : ℕ) (hl : l%5≠1)
    (h : l ∣ 360*x+1 ∨ l ∣ 240*x+1 ∨ l ∣ 480*x+1) : Shape 5 (720*x+1) 4 :=
  five_cofactor_construction x l hl h (shape_of_row (by omega)) twoDivisor_quartet

/-- The surviving quartic test for h = s t, with s congruent to one mod 5. -/
theorem quartic_cofactor_row {p s t : ℕ} (hs : s%5=1)
    (he : p+1=2*s*t) (hd : 8*s^3 ∣ t+1 ∨ 8*s^3 ∣ t+p) : IntegralBaseRow p (2*s) := by
  refine Or.inr (Or.inr (Or.inl ⟨by omega,?_⟩))
  rcases hd with ⟨w,hw⟩|⟨w,hw⟩
  · left; refine ⟨w,?_⟩
    calc
      _ = 2*s*(t+1) := by rw [he]; ring
      _ = _ := by rw [hw]; ring
  · right; refine ⟨w,?_⟩
    calc
      _ = 2*s*(t+p) := by rw [he]; ring
      _ = _ := by rw [hw]; ring
theorem quartic_cofactor_sufficient {p s t : ℕ} (hp : p%5=1) (hs : s%5=1)
    (he : p+1=2*s*t) (hd : 8*s^3 ∣ t+1 ∨ 8*s^3 ∣ t+p) : Shape 5 p 4 :=
  shape_of_row hp (by omega : 1<2*s) (quartic_cofactor_row hs he hd)

end ErdosStraus.Geometric







