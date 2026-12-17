import ErdosStraus.PrimePositionElevenValuation

namespace ErdosStraus.PrimePositionParity

open Finset PrimePositionCounts PrimePositionDoubleLaw PrimePositionCubicSymmetry
open PrimePositionQuinticSymmetry PrimePositionElevenValuation

/-- Among divisors d of x² congruent to x modulo h, complementary divisors
pair off around the unique fixed divisor d=x. -/
theorem odd_center {h x : ℕ} (hx : 0<x) (hc : x.Coprime h) :
    Odd ((x^2).divisors.filter fun d : ℕ => (d:ZMod h)=x).card := by
  classical
  let S := (x^2).divisors.filter fun d : ℕ => (d:ZMod h)=x
  let f (d : ℕ) := x^2/d
  have xm : x∈S := mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨dvd_pow_self x (by decide : (2:ℕ)≠0),pow_ne_zero _ hx.ne'⟩,rfl⟩
  have pair {d : ℕ} (hd : d∈S) : d*f d=x^2 ∧ f d∈S ∧ f (f d)=d := by
    obtain ⟨mem,hres⟩ := mem_filter.mp hd
    have dv := Nat.dvd_of_mem_divisors mem
    have eqn : d*f d=x^2 := Nat.mul_div_cancel' dv
    have hD : f d∣x^2 := ⟨d,eqn.symm.trans (mul_comm ..)⟩
    have hpos : 0<f d := Nat.pos_of_dvd_of_pos hD (pow_pos hx _)
    have hu : IsUnit (x:ZMod h) := (ZMod.isUnit_iff_coprime ..).mpr hc
    have same : ((f d:ℕ):ZMod h) = x := by
      apply hu.mul_left_cancel
      have z := congrArg (fun n : ℕ => (n:ZMod h)) eqn
      simpa only [Nat.cast_mul,Nat.cast_pow,hres,pow_two] using z
    refine ⟨eqn,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hD,pow_ne_zero _ hx.ne'⟩,same⟩,?_⟩
    change x^2 / f d=d
    rw [←eqn,Nat.mul_div_cancel _ hpos]
  have flip {d : ℕ} (hd : d∈S) : d<x ↔ x<f d := by
    have eqn := (pair hd).1
    constructor
    · intro lt
      by_contra! le
      have bd := (Nat.mul_le_mul_left d le).trans_lt (Nat.mul_lt_mul_of_pos_right lt hx)
      rw [eqn,pow_two] at bd
      exact lt_irrefl _ bd
    · intro lt
      by_contra! le
      have bd := (Nat.mul_lt_mul_of_pos_left lt hx).trans_le (Nat.mul_le_mul_right (f d) le)
      rw [eqn,pow_two] at bd
      exact lt_irrefl _ bd
  let A := S.filter (·<x)
  let B := S.filter (x<·)
  have eqCards : A.card=B.card := by
    apply card_bij (fun d _ => f d)
    · intro d hd
      obtain ⟨hs,hl⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨(pair hs).2.1,(flip hs).mp hl⟩
    · intro d hd e he eqn
      exact ((pair (mem_filter.mp hd).1).2.2).symm.trans
        ((congrArg f eqn).trans (pair (mem_filter.mp he).1).2.2)
    · intro e he
      obtain ⟨hs,hl⟩ := mem_filter.mp he
      obtain ⟨_,hf,hh⟩ := pair hs
      exact ⟨f e,mem_filter.mpr ⟨hf,(flip hf).mpr (by rw [hh]; exact hl)⟩,hh⟩
  have part := S.filter_card_add_filter_neg_card_eq_card (·<x)
  have split : S.filter (fun d => ¬ d<x) = insert x B := by
    ext d
    simp only [B,mem_filter,mem_insert]
    constructor
    · rintro ⟨hs,hl⟩
      rcases lt_or_eq_of_le (le_of_not_gt hl) with h|h
      · exact Or.inr ⟨hs,h⟩
      · exact Or.inl h.symm
    · rintro (rfl|⟨hs,hl⟩)
      · exact ⟨xm,lt_irrefl _⟩
      · exact ⟨hs,hl.not_gt⟩
  rw [split,card_insert_of_notMem (by simp [B])] at part
  change A.card+(B.card+1)=S.card at part
  exact ⟨A.card, by change S.card=_; omega⟩

/-- The opposite centered residue has even multiplicity at every modulus
greater than two. Thus the two opposite centered classes always differ. -/
theorem even_opposite_center {h x : ℕ} (hh : 2<h) (hx : 0<x) (hc : x.Coprime h) :
    Even ((x^2).divisors.filter fun d : ℕ => (d:ZMod h)=-(x:ZMod h)).card := by
  have nd : ¬h∣2 := fun hd => hh.not_ge (Nat.le_of_dvd (by decide) hd)
  have he := twice_unorderedBinaryCount (by omega : 0<h) hx hc
  rw [card_binaryCompletions (by omega) hx hc,if_neg nd,add_zero] at he
  have same : binaryCompletionDivisors h x =
      (x^2).divisors.filter fun d : ℕ => (d:ZMod h)=-(x:ZMod h) := by
    ext d
    simp only [binaryCompletionDivisors,mem_filter,←ZMod.natCast_eq_zero_iff,
      Nat.cast_add,eq_neg_iff_add_eq_zero]
  rw [same] at he
  exact ⟨unorderedBinaryCount h x,by omega⟩

/-- Negation is never a translation symmetry of all the unit-residue
multiplicities for divisors of a square at a modulus above two. -/
theorem negative_identity_excluded {h x : ℕ} (hh : 2<h) (hx : 0<x) (hc : x.Coprime h) :
    ¬∀ a : (ZMod h)ˣ, countAt x a = countAt x (a*(-1)) := by
  intro hrot
  let a := ZMod.unitOfCoprime x hc
  have ha : (a:ZMod h)=x := ZMod.coe_unitOfCoprime ..
  have rot := hrot a
  simp [countAt,ha] at rot
  obtain ⟨u,hu⟩ := odd_center hx hc
  obtain ⟨v,hv⟩ := even_opposite_center hh hx hc
  omega

private theorem count_formula {k p h x : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hh : 0<h) (hl : h<p) (he : k*x=p+h) :
    typeICount k p x = ((x^2).divisors.filter fun d : ℕ => (d:ZMod h) = -((p:ZMod h)*x)).card := by
  rw [typeI_exact hp hk hh hl he]
  apply congrArg Finset.card
  ext d
  simp only [twistedDivisors,mem_filter,←ZMod.natCast_eq_zero_iff,Nat.cast_add,
    Nat.cast_mul,eq_neg_iff_add_eq_zero]

private theorem input_unit {k p h x : ℕ} (hp : p.Prime) (hh : 0<h) (hl : h<p)
    (he : k*x=p+h) : x.Coprime h := by
  have hc := hp.coprime_iff_not_dvd.mpr (fun hd => hl.not_ge (Nat.le_of_dvd hh hd))
  exact (Nat.coprime_add_self_left.mpr hc).coprime_dvd_left
    (show x∣p+h by rw [←he]; exact dvd_mul_left ..)

/-- Translation by the negative input residue preserving the divisor
distribution forces an odd Type I count at any admissible gap. -/
theorem typeI_odd_of_negative_period {k p h x : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hh : 0<h) (hl : h<p) (he : k*x=p+h) (g : (ZMod h)ˣ) (hg : (g:ZMod h)=-(p:ZMod h))
    (period : ∀ a : (ZMod h)ˣ, countAt x a = countAt x (a*g)) :
    Odd (typeICount k p x) := by
  have hx : 0<x := by by_contra! hz; simp [show x=0 by omega] at he; omega
  have unitX := input_unit hp hh hl he
  let a := ZMod.unitOfCoprime x unitX
  have aval : (a:ZMod h)=x := ZMod.coe_unitOfCoprime ..
  have hc : Odd (countAt x a) := by simpa only [countAt,aval] using odd_center hx unitX
  rw [period a] at hc
  have target : ((a*g : (ZMod h)ˣ):ZMod h) = -((p:ZMod h)*x) := by
    rw [Units.val_mul,aval,hg]
    ring
  rw [count_formula hp hk hh hl he]
  simpa only [countAt,target] using hc

/-- At every admissible gap, the negative identity prime class forces an odd
Type I count and excludes exact doubling. -/
theorem typeI_odd_of_neg_one {k p h x : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hh : 0<h) (hl : h<p) (he : k*x=p+h) (hn : (p:ZMod h) = -1) :
    Odd (typeICount k p x) := by
  have hx : 0<x := by by_contra! hz; simp [show x=0 by omega] at he; omega
  rw [count_formula hp hk hh hl he,hn]
  simpa using odd_center hx (input_unit hp hh hl he)

theorem third_not_doubles_of_negative {p : ℕ} (hp : p.Prime) (hl : 11<p)
    (hp4 : p%4=1) (hp11 : p%11=10) : ¬doubles 3 p := by
  have hn : (p:ZMod 11) = -1 := by rw [←ZMod.natCast_mod p 11,hp11]; decide
  obtain ⟨w,hw⟩ := typeI_odd_of_neg_one hp (by decide : 2≤4) (by decide : 0<11) hl
    (show 4*(p/4+3)=p+11 by omega) hn
  unfold doubles
  omega

private theorem marked_odd {k p x q : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hl : 11<p) (he : k*x=p+11) (hq : q∈x.primeFactors) (hv : 5∣2*x.factorization q+1)
    (hr : q%11=3 ∨ q%11=4 ∨ q%11=5 ∨ q%11=9)
    (hn : p%11=2 ∨ p%11=6 ∨ p%11=7 ∨ p%11=8 ∨ p%11=10) :
    Odd (typeICount k p x) := by
  have qc : q.Coprime 11 := by
    have hz : q%11≠0 := by omega
    exact ((show Nat.Prime 11 by decide).coprime_iff_not_dvd.mpr (mt Nat.mod_eq_zero_of_dvd hz)).symm
  let u := ZMod.unitOfCoprime q qc
  have uval : (u:ZMod 11)=q := ZMod.coe_unitOfCoprime ..
  have qr : (q:ZMod 11)=3 ∨ (q:ZMod 11)=4 ∨ (q:ZMod 11)=5 ∨ (q:ZMod 11)=9 := by
    rw [←ZMod.natCast_mod q 11]
    rcases hr with hr|hr|hr|hr <;> simp [hr]
  have pr : (p:ZMod 11)=2 ∨ (p:ZMod 11)=6 ∨ (p:ZMod 11)=7 ∨ (p:ZMod 11)=8 ∨ (p:ZMod 11)=10 := by
    rw [←ZMod.natCast_mod p 11]
    rcases hn with hn|hn|hn|hn|hn <;> simp [hn]
  have cube : u^5=1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,uval,Units.val_one]
    rcases qr with h|h|h|h <;> rw [h] <;> decide
  have per : u^(2*x.factorization q+1)=1 := by
    obtain ⟨v,hv⟩ := hv
    rw [hv,pow_mul,cube,one_pow]
  have orbit : ∀ r s : ZMod 11, (r=3 ∨ r=4 ∨ r=5 ∨ r=9) →
      (s=2 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=10) → ∃ i : Fin 5, r^i.val = -s := by decide +kernel
  obtain ⟨i,hi⟩ := orbit _ _ qr pr
  apply typeI_odd_of_negative_period hp hk (by decide : 0<11) hl he (u^i.val)
  · rw [Units.val_pow_eq_pow_val,uval,hi]
  intro a
  have step (j : ℕ) : countAt x a = countAt x (a*u^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,←mul_assoc]
      exact ih.trans (rotation_of_local_length hq u uval.symm per _)
  exact step i.val

theorem third_not_doubles_of_valuation {p q e : ℕ} (hp : p.Prime) (hl : 11<p)
    (hp4 : p%4=1) (hpr : p%11=2 ∨ p%11=6 ∨ p%11=7 ∨ p%11=8 ∨ p%11=10)
    (hq : q.Prime) (hc : q.Coprime 4) (hqr : q%11=3 ∨ q%11=4 ∨ q%11=5 ∨ q%11=9)
    (he : 0<e) (hfive : 5∣2*e+1) (hd : q^e∣p+11) (hn : ¬q^(e+1)∣p+11) :
    ¬doubles 3 p := by
  obtain ⟨hfactor,hv⟩ := valuation_in_third hp4 hq hc he hd hn
  obtain ⟨w,hw⟩ := marked_odd hp (by decide : 2≤4) hl (show 4*(p/4+3)=p+11 by omega)
    hfactor (hv ▸ hfive) hqr hpr
  unfold doubles
  omega

#print axioms odd_center
#print axioms even_opposite_center
#print axioms negative_identity_excluded
#print axioms typeI_odd_of_negative_period
#print axioms typeI_odd_of_neg_one
#print axioms third_not_doubles_of_negative
#print axioms third_not_doubles_of_valuation

end ErdosStraus.PrimePositionParity
