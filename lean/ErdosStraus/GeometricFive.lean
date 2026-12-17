import ErdosStraus.GeometricSmall
import ErdosStraus.GeometricPrimitive
import Mathlib.Data.Nat.Factorization.Induction

namespace ErdosStraus.Geometric

/-- A prime outside the residue one in one of the three shifted cofactors. -/
def FiveFactor (x : ℕ) : Prop := ∃ l : ℕ, l.Prime ∧ l%5≠1 ∧
  (l ∣ 360*x+1 ∨ l ∣ 240*x+1 ∨ l ∣ 480*x+1)

/-- The quartic alternative after all three cofactors have only 1 mod 5 primes. -/
def FiveQuartic (x : ℕ) : Prop := ∃ s t : ℕ, 360*x+1=s*t ∧ s%8=7 ∧
  (8*s^3 ∣ t+1 ∨ 8*s^3 ∣ t+(720*x+1))

/-- Conditions on every prime divisor propagate multiplicatively to every divisor. -/
theorem divisor_mod_one {N M : ℕ} (hN : 0<N) (hM : 1<M)
    (h : ∀ l : ℕ, l.Prime → l ∣ N → l%M=1) {d : ℕ} (hd : d ∣ N) : d%M=1 := by
  revert hd
  induction d using induction_on_primes with
  | zero => simp [hN.ne']
  | one => intro; exact Nat.mod_eq_of_lt hM
  | prime_mul l d hl ih =>
    intro hd
    have h₁ := h l hl ((dvd_mul_right l d).trans hd)
    have h₂ := ih ((dvd_mul_left d l).trans hd)
    rw [Nat.mul_mod,h₁,h₂,Nat.one_mul,Nat.mod_eq_of_lt hM]

private theorem divide_prime_product {r n q : ℕ} (hr : r.Prime) (hd : q ∣ r*n) :
    q ∣ n ∨ ∃ s, q=r*s ∧ s ∣ n := by
  by_cases h : r ∣ q
  · obtain ⟨s,rfl⟩ := h
    exact Or.inr ⟨s,rfl,Nat.dvd_of_mul_dvd_mul_left hr.pos hd⟩
  · exact Or.inl ((hr.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)

private theorem allShifts {x : ℕ} (hf : ¬ FiveFactor x) {w d : ℕ}
    (hw : w=360*x+1 ∨ w=240*x+1 ∨ w=480*x+1) (hd : d ∣ w) : d%5=1 := by
  apply divisor_mod_one (by rcases hw with h|h|h <;> omega) (by decide) _ hd
  intro l hl hdiv
  by_contra hn
  apply hf; refine ⟨l,hl,hn,?_⟩
  rcases hw with rfl|rfl|rfl <;> tauto

private theorem splitTwo {x d : ℕ} (hf : ¬FiveFactor x) (hd : d ∣ (720*x+1)+1) :
    d%5=1 ∨ ∃ s, d=2*s ∧ s ∣ 360*x+1 ∧ s%5=1 ∧ d%5=2 := by
  rw [show 720*x+1+1=2*(360*x+1) by ring] at hd
  rcases divide_prime_product Nat.prime_two hd with h|⟨s,he,hs⟩
  · exact Or.inl (allShifts hf (Or.inl rfl) h)
  · have hm := allShifts hf (Or.inl rfl) hs
    exact Or.inr ⟨s,he,hs,hm,by omega⟩

private theorem splitThree {x d w : ℕ} (hf : ¬FiveFactor x) (hw : w=240*x+1 ∨ w=480*x+1)
    (hd : d ∣ 3*w) : d%5=1 ∨ (d%5=3 ∧ 3 ∣ d) := by
  rcases divide_prime_product Nat.prime_three hd with h|⟨s,he,hs⟩
  · exact Or.inl (allShifts hf (Or.inr hw) h)
  · have hm := allShifts hf (Or.inr hw) hs
    exact Or.inr ⟨by omega,⟨s,he⟩⟩

private theorem integral_forces_quartic {x q : ℕ} (hf : ¬FiveFactor x)
    (row : IntegralBaseRow (720*x+1) q) : FiveQuartic x := by
  let p := 720*x+1
  change IntegralBaseRow p q at row
  have shift2 : p+2=3*(240*x+1) := by dsimp [p]; ring
  have shift3 : 2*p+1=3*(480*x+1) := by dsimp [p]; ring
  have quad (c : ℕ) (hc : c=1 ∨ c=p) (hq : q%5=2) (hd : q^4 ∣ p+1+q*c) : FiveQuartic x := by
    have hq1 : q ∣ p+1 := (Nat.dvd_add_iff_left (dvd_mul_right q c)).mpr
      ((dvd_pow_self q (by decide : 4≠0)).trans hd)
    rcases splitTwo hf hq1 with hm|⟨s,he,hs,hm,hq'⟩
    · omega
    obtain ⟨t,ht⟩ := hs
    have hspos : 0<s := by omega
    have heP : p+1=2*s*t := by dsimp [p]; nlinarith [ht]
    have hprod : (2*s)*(8*s^3) ∣ (2*s)*(t+c) := by
      simpa only [he,heP,show (2*s)^4=2*s*(8*s^3) by ring,Nat.mul_add] using hd
    have h8 := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (by decide) hspos) hprod
    have ht8 := (dvd_mul_right 8 (s^3)).trans h8
    have hp8 : p%8=1 := by dsimp [p]; omega
    have ht7 : t%8=7 := by rcases hc with rfl|rfl <;> omega
    have hst := Nat.mul_mod s t 8
    rw [←ht,ht7,show (360*x+1)%8=1 by omega] at hst
    exact ⟨s,t,ht,by omega,by rcases hc with rfl|rfl <;> tauto⟩
  rcases row with ⟨hm,hd⟩|⟨hm,hd⟩|⟨hm,hd⟩|⟨hm,hd⟩|⟨hm,hd⟩
  · rcases splitTwo hf hd with h|⟨_,_,_,_,h⟩ <;> omega
  · have hd' := (dvd_pow_self q (by decide : 2≠0)).trans hd
    rcases splitTwo hf hd' with h|⟨s,he,_,_,h⟩
    · omega
    · have h4 : 4 ∣ p+1 := (show 4 ∣ q^2 from ⟨s^2,by rw [he]; ring⟩).trans hd
      dsimp [p] at h4; omega
  · rcases hd with hd|hd
    · exact quad 1 (Or.inl rfl) hm (by simpa using hd)
    · exact quad p (Or.inr rfl) hm (by simpa [mul_comm p q] using hd)
  · rcases hd with hd|hd
    · rw [shift2] at hd
      have := splitThree hf (Or.inl rfl) hd; omega
    · rw [shift3] at hd
      have := splitThree hf (Or.inr rfl) hd; omega
  · have imp {w : ℕ} (hw : w=240*x+1 ∨ w=480*x+1) (hd : q^3 ∣ 3*w) : False := by
      have H := splitThree hf hw ((dvd_pow_self q (by decide : 3≠0)).trans hd)
      rcases H with h|⟨_,d⟩
      · omega
      · obtain ⟨s,he⟩ := d
        have h9 : 9 ∣ 3*w := (show 9 ∣ q^3 from ⟨3*s^3,by rw [he]; ring⟩).trans hd
        rcases hw with rfl|rfl <;> omega
    rcases hd with hd|hd
    · exact False.elim (imp (Or.inl rfl) (shift2 ▸ hd))
    · exact False.elim (imp (Or.inr rfl) (shift3 ▸ hd))

/-- Entire negative direction of the five-over-prime pointwise theorem for
    canonical normalized bases, including all positive exponents. -/
theorem five_shape_necessity {x a b e : ℕ} (hb : 0<b) (hba : b<a)
    (hab : a.Coprime b) (hap : a.Coprime (720*x+1)) (hbp : b.Coprime (720*x+1))
    (h : ShapeAt 5 (720*x+1) 4 a b e) : FiveFactor x ∨ FiveQuartic x := by
  by_cases hf : FiveFactor x
  · exact Or.inl hf
  right
  by_cases b1 : b=1
  · subst b
    have hi : IntegralShape 5 (720*x+1) 4 a e := by simpa [ShapeAt,IntegralShape] using h
    have ha : 5<a := by
      by_contra! hn; exact smallIntegralBase_excluded (by omega) (by omega) hn hi
    exact integral_forces_quartic hf (integralBaseRows_necessary (by omega) ha hap hi)
  · obtain ⟨_,hd,hm⟩ := nonintegralQuartet_necessary (by omega) (by omega) (by omega) hab hap hbp h
    have A := splitTwo hf ((dvd_mul_right _ _).trans hd)
    have B := splitTwo hf ((dvd_mul_left _ _).trans hd)
    rcases A with h|⟨_,_,_,_,h⟩ <;> rcases B with h'|⟨_,_,_,_,h'⟩ <;> omega

/-- Any successful row has a base coprime to the prime target. -/
private theorem row_coprime {p q : ℕ} (hp : p.Prime) (hp2 : 2<p) (h : IntegralBaseRow p q) :
    q.Coprime p := by
  have hq : q ∣ p+1 ∨ q ∣ p+2 ∨ q ∣ 2*p+1 := by
    rcases h with ⟨_,d⟩|⟨_,d⟩|⟨_,d⟩|⟨_,d⟩|⟨_,d⟩
    · exact Or.inl d
    · exact Or.inl ((dvd_pow_self q (by decide : 2≠0)).trans d)
    · left; rcases d with d|d
      · exact (Nat.dvd_add_iff_left (dvd_refl q)).mpr ((dvd_pow_self q (by decide : 4≠0)).trans d)
      · exact (Nat.dvd_add_iff_left (dvd_mul_left q p)).mpr ((dvd_pow_self q (by decide : 4≠0)).trans d)
    · exact Or.inr d
    · right; rcases d with d|d
      · exact Or.inl ((dvd_pow_self q (by decide : 3≠0)).trans d)
      · exact Or.inr ((dvd_pow_self q (by decide : 3≠0)).trans d)
  apply Nat.Coprime.symm; apply hp.coprime_iff_not_dvd.mpr; intro hd
  rcases hq with h|h|h
  · have := (Nat.dvd_add_iff_right (dvd_refl p)).mpr (hd.trans h)
    have := Nat.le_of_dvd (by decide : 0<1) this; omega
  · have := (Nat.dvd_add_iff_right (dvd_refl p)).mpr (hd.trans h)
    have := Nat.le_of_dvd (by decide : 0<2) this; omega
  · have := (Nat.dvd_add_iff_right (dvd_mul_left p 2)).mpr (hd.trans h)
    have := Nat.le_of_dvd (by decide : 0<1) this; omega

/-- The cofactor and quartic alternatives actually produce a reduced ratio
    coprime to the target, which permits canonical stripping of the result. -/
theorem five_conditions_primitive {x : ℕ} (hp : (720*x+1).Prime) (h : FiveFactor x ∨ FiveQuartic x) :
    ∃ a b e : ℕ, 0<b ∧ b<a ∧ a.Coprime b ∧ a.Coprime (720*x+1) ∧ b.Coprime (720*x+1) ∧
      ShapeAt 5 (720*x+1) 4 a b e := by
  have hplen := hp.two_le
  have integral {q : ℕ} (hq : 1<q) (hr : IntegralBaseRow (720*x+1) q) :
      ∃ a b e : ℕ, 0<b ∧ b<a ∧ a.Coprime b ∧ a.Coprime (720*x+1) ∧ b.Coprime (720*x+1) ∧
        ShapeAt 5 (720*x+1) 4 a b e := by
    obtain ⟨e,_,he⟩ := integralBaseRows_sufficient (by omega) hr
    exact ⟨q,1,e,by decide,hq,by simp,row_coprime hp (by omega) hr,by simp,by simpa [ShapeAt,IntegralShape] using he⟩
  by_cases hf : FiveFactor x
  · obtain ⟨l,_,hl,hd⟩ := hf
    apply five_cofactor_construction x l hl hd (fun hq hr => integral hq hr)
    intro A B hb hba hc hdiv hm
    have cop (d : ℕ) (hd : d ∣ 720*x+1+1) : d.Coprime (720*x+1) := by
      apply Nat.Coprime.symm; apply hp.coprime_iff_not_dvd.mpr; intro hd'
      have := (Nat.dvd_add_iff_right (dvd_refl (720*x+1))).mpr (hd'.trans hd)
      have := Nat.le_of_dvd (by decide : 0<1) this; omega
    exact ⟨A,B,1,hb,hba,hc,cop A ((dvd_mul_right _ _).trans hdiv),
      cop B ((dvd_mul_left _ _).trans hdiv),twoDivisor_shapeAt hdiv hm⟩
  · obtain ⟨s,t,ht,_,hq⟩ := h.resolve_left hf
    have hm := allShifts hf (Or.inl rfl) (show s ∣ 360*x+1 from ⟨t,ht⟩)
    apply integral (by omega : 1<2*s)
    exact quartic_cofactor_row hm (by nlinarith [ht]) hq

/-- Sufficient prime-factor hypotheses eliminating both branches of the
    classification (the first cofactor only needs residue 1 modulo 20). -/
theorem five_conditions_excluded {x : ℕ}
    (hh : ∀ l : ℕ, l.Prime → l ∣ 360*x+1 → l%20=1)
    (huv : ∀ l : ℕ, l.Prime → (l ∣ 240*x+1 ∨ l ∣ 480*x+1) → l%5=1) :
    ¬(FiveFactor x ∨ FiveQuartic x) := by
  rintro (⟨l,hl,hr,hd⟩|⟨s,t,ht,hs,_⟩)
  · rcases hd with hd|hd
    · have := hh l hl hd; omega
    · exact hr (huv l hl hd)
  · have h := divisor_mod_one (by omega) (by decide : 1<20) hh (show s ∣ 360*x+1 from ⟨t,ht⟩)
    omega
end ErdosStraus.Geometric

