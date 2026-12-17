import ErdosStraus.PrimePositionThreeExact
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

namespace ErdosStraus.PrimePositionFiveExact

open Finset PrimePositionCounts PrimePositionThreeExact

private def quartic (a : ZMod 5) : GaussianInt :=
  if a=0 then 0 else if a=1 then 1 else if a=2 then ⟨0,1⟩
  else if a=3 then ⟨0,-1⟩ else -1

private def sign (a : ZMod 5) : ℤ :=
  if a=0 then 0 else if a=1 ∨ a=4 then 1 else -1

private def quarticNat : ℕ →*₀ GaussianInt where
  toFun n := quartic (n:ZMod 5)
  map_zero' := by decide
  map_one' := by decide
  map_mul' a b := by
    rw [Nat.cast_mul]
    exact (show ∀ u v : ZMod 5, quartic (u*v)=quartic u*quartic v by decide +kernel) _ _

private def signNat : ℕ →*₀ ℤ where
  toFun n := sign (n:ZMod 5)
  map_zero' := by decide
  map_one' := by decide
  map_mul' a b := by
    rw [Nat.cast_mul]
    exact (show ∀ u v : ZMod 5, sign (u*v)=sign u*sign v by decide +kernel) _ _

/-- Divisor multiplicity contributed by all prime factors of x in one residue class. -/
def factorWeight (x : ℕ) (a : ZMod 5) : ℕ :=
  ∏ q ∈ x.primeFactors, if (q:ZMod 5)=a then 2*x.factorization q+1 else 1

private theorem weight_pos (x : ℕ) (a : ZMod 5) : 0 < factorWeight x a := by
  apply prod_pos
  intro q _
  split <;> omega

private theorem marked_weight {x : ℕ} (hmark : ∃ q∈x.primeFactors, q%5=4) :
    3 ≤ factorWeight x 4 := by
  obtain ⟨q,hq,hr⟩ := hmark
  have hq' : (q : ZMod 5)=4 := by rw [← ZMod.natCast_mod q 5,hr]; rfl
  have hv : x.factorization q≠0 := by
    exact Finsupp.mem_support_iff.mp (x.support_factorization.symm ▸ hq)
  have hh := single_le_prod' (s:=x.primeFactors)
    (f:=fun r : ℕ => if (r : ZMod 5)=4 then 2*x.factorization r+1 else 1)
    (fun _ _ => by dsimp only; split <;> omega) hq
  dsimp only at hh
  rw [if_pos hq'] at hh
  exact (by omega : 3 ≤ 2*x.factorization q+1).trans hh

private theorem nonzero_factor {x q : ℕ} (hn : (x:ZMod 5)≠0) (h : q∈x.primeFactors) :
    (q:ZMod 5)≠0 := fun hz => hn ((ZMod.natCast_eq_zero_iff ..).mpr
      (((ZMod.natCast_eq_zero_iff ..).mp hz).trans (Nat.dvd_of_mem_primeFactors h)))

private theorem quadratic_sum {x : ℕ} (hx : (x:ZMod 5)≠0) :
    (∑ d ∈ (x^2).divisors, sign (d:ZMod 5)) = (factorWeight x 1 : ℤ)*factorWeight x 4 := by
  change (∑ d ∈ _, signNat d) = _
  have hx' : x≠0 := by rintro rfl; exact hx rfl
  rw [signed_divisor_sum_square signNat hx' (fun q hq => by
    change sign (q:ZMod 5)=1 ∨ sign (q:ZMod 5)= -1
    exact (show ∀ a : ZMod 5, a≠0 → sign a=1 ∨ sign a= -1 by decide) _ (nonzero_factor hx hq))]
  unfold factorWeight
  rw [Nat.cast_prod,Nat.cast_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro q hq
  change (if sign (q:ZMod 5)=1 then _ else _) = _
  have hn := nonzero_factor hx hq
  by_cases h1 : (q:ZMod 5)=1
  · simp [h1,sign,show (1:ZMod 5)≠0 by decide,show (1:ZMod 5)≠4 by decide]
  · by_cases h4 : (q:ZMod 5)=4
    · simp [h4,sign,show (4:ZMod 5)≠0 by decide,show (4:ZMod 5)≠1 by decide]
    · simp [sign,hn,h1,h4]

private theorem quartic_local_unit (a : ZMod 5) (ha : a≠0) (hb : a≠1) (v : ℕ) :
    (∑ i ∈ range (2*v+1), (quartic a)^i).norm = 1 := by
  have period := (show ∀ a : ZMod 5, a≠0 → a≠1 →
    (∑ i ∈ range 4, (quartic a)^i)=0 by decide +kernel) a ha hb
  induction v using Nat.twoStepInduction with
  | zero => simp
  | one => exact (show ∀ a : ZMod 5, a≠0 → a≠1 →
      (∑ i ∈ range 3, (quartic a)^i).norm=1 by decide +kernel) a ha hb
  | more v ih _ =>
    rw [show 2*(v+2)+1 = (2*v+1)+4 by omega, sum_range_add]
    simp only [pow_add,← mul_sum,period,mul_zero,add_zero,ih]

private theorem quartic_norm {x : ℕ} (hx : (x:ZMod 5)≠0) :
    (∑ d ∈ (x^2).divisors, quartic (d:ZMod 5)).norm = (factorWeight x 1 : ℤ)^2 := by
  change Zsqrtd.normMonoidHom (∑ d ∈ _, quarticNat d) = _
  have hx' : x≠0 := by rintro rfl; exact hx rfl
  rw [divisor_sum_square_factors quarticNat hx', map_prod]
  unfold factorWeight
  rw [Nat.cast_prod, ← prod_pow]
  apply prod_congr rfl
  intro q hq
  change (∑ i ∈ range _, (quartic (q:ZMod 5))^i).norm = _
  by_cases h : (q:ZMod 5)=1
  · rw [h,if_pos rfl,show quartic 1=1 by decide]
    simp [pow_two]
    simpa using (Zsqrtd.norm_natCast (d := -1) (2*x.factorization q+1))
  · rw [if_neg h,quartic_local_unit _ (nonzero_factor hx hq) h]
    simp

private def count (x : ℕ) (a : ZMod 5) : ℕ :=
  ((x^2).divisors.filter fun d : ℕ => (d : ZMod 5)=a).card

private theorem partition {R : Type*} [CommRing R] (x : ℕ) (f : ZMod 5 → R) :
    (∑ d∈(x^2).divisors, f (d:ZMod 5)) = ∑ a : ZMod 5, (count x a : R)*f a := by
  simp only [count,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

private theorem raw_bias {x : ℕ} (hx : (x:ZMod 5)≠0) :
    (count x 1 : ℤ)+count x 4-count x 2-count x 3 = (factorWeight x 1 : ℤ)*factorWeight x 4 ∧
    ((count x 1:ℤ)-count x 4)^2 + ((count x 2:ℤ)-count x 3)^2 = (factorWeight x 1 : ℤ)^2 := by
  have uni : (univ : Finset (ZMod 5))={0,1,2,3,4} := by decide
  have a := quadratic_sum hx
  have b := quartic_norm hx
  rw [partition x sign,uni] at a
  rw [partition x quartic,uni] at b
  repeat' rw [sum_insert (by decide)] at a b
  rw [sum_singleton] at a b
  have qa : sign 0=0 ∧ sign 1=1 ∧ sign 2= -1 ∧ sign 3= -1 ∧ sign 4=1 := by decide
  simp only [qa.1,qa.2.1,qa.2.2.1,qa.2.2.2.1,qa.2.2.2.2,mul_one,mul_neg,mul_zero,zero_add] at a
  have qb : quartic 0=0 ∧ quartic 1=1 ∧ quartic 2=⟨0,1⟩ ∧ quartic 3=⟨0,-1⟩ ∧ quartic 4= -1 := by decide
  simp only [qb.1,qb.2.1,qb.2.2.1,qb.2.2.2.1,qb.2.2.2.2,mul_one,mul_neg,mul_zero,zero_add,
    Zsqrtd.norm_def,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul,
    Zsqrtd.re_neg,Zsqrtd.im_neg,Zsqrtd.re_natCast,Zsqrtd.im_natCast] at b
  exact ⟨by linarith only [a], by nlinarith only [b]⟩

private theorem reflected {x : ℕ} {a b : ZMod 5} (ha : a≠0) (hb : b≠0)
    (h : (x:ZMod 5)^2=a*b) : count x a = count x b := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  unfold count
  rw [card_filter,card_filter,← Nat.sum_div_divisors (x^2) (fun n : ℕ => if (n:ZMod 5)=b then 1 else 0)]
  apply sum_congr rfl
  intro d hd
  have mult : (d:ZMod 5)*((x^2/d:ℕ):ZMod 5)=a*b := by
    rw [←Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),Nat.cast_pow,h]
  have iff : (d:ZMod 5)=a ↔ ((x^2/d:ℕ):ZMod 5)=b := by
    constructor
    · intro he
      rw [he] at mult
      exact mul_left_cancel₀ ha mult
    · intro he
      rw [he] at mult
      exact mul_right_cancel₀ hb mult
  simp only [iff]

private theorem count_classes {p x : ℕ} (hp : p.Prime) (hp5 : 5<p) (he : 4*x=p+5) :
    typeICount 4 p x=count x ((p:ZMod 5)^2) ∧ 2*typeIICount 4 p x=count x (p:ZMod 5) ∧
    (x:ZMod 5)= -p ∧ (x:ZMod 5)≠0 := by
  have xp : (4:ZMod 5)*x=p := by
    simpa [show (5:ZMod 5)=0 by decide] using congrArg (fun n : ℕ => (n:ZMod 5)) he
  have hx := (show ∀ p x : ZMod 5, 4*x=p → x= -p by decide) p x xp
  have hn : (p:ZMod 5)≠0 := by
    intro h
    have := (Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff ..).mp h)
    omega
  have card (n : ℕ) :
      ((x^2).divisors.filter fun d => 5∣d+n).card=count x (-(n:ZMod 5)) := by
    apply congrArg Finset.card
    ext d
    simp only [mem_filter,← ZMod.natCast_eq_zero_iff,Nat.cast_add,eq_neg_iff_add_eq_zero]
  have i := typeI_exact hp (by decide : 2≤4) (by decide : 0<5) hp5 he
  have ii := typeII_exact hp (by decide : 2≤4) (by decide : 0<5) hp5 he
  change typeICount 4 p x=((x^2).divisors.filter fun d => 5∣d+p*x).card at i
  change 2*typeIICount 4 p x+(if 5∣2 then 1 else 0)=((x^2).divisors.filter fun d => 5∣d+x).card at ii
  norm_num [card,hx] at ii
  rw [card,Nat.cast_mul,hx,mul_neg,neg_neg,← sq] at i
  exact ⟨i,ii,hx,hx ▸ neg_ne_zero.mpr hn⟩

/-- At p ≡ 4 modulo five the magnitude of the imbalance is exactly the
product contributed by prime divisors congruent to one. -/
theorem five_four_discrepancy {p x : ℕ} (hp : p.Prime) (hp5 : 5<p) (he : 4*x=p+5)
    (hr : p%5=4) : |(typeICount 4 p x : ℤ) - 2*typeIICount 4 p x| = factorWeight x 1 := by
  obtain ⟨hi,hii,hx,hn⟩ := count_classes hp hp5 he
  have hr' : (p:ZMod 5) = 4 := by rw [←ZMod.natCast_mod p 5,hr]; rfl
  have ref := reflected (x:=x) (a:=2) (b:=3) (by decide) (by decide)
    (by rw [hx,hr']; decide)
  rw [hr',show (4:ZMod 5)^2=1 by decide] at hi
  rw [hr'] at hii
  have norm := (raw_bias hn).2
  rw [ref,sub_self,zero_pow (by decide),add_zero] at norm
  have h := (sq_eq_sq_iff_abs_eq_abs ..).mp norm
  rw [abs_of_nonneg (Int.natCast_nonneg _)] at h
  rw [hi]
  have hi' : 2*(typeIICount 4 p x : ℤ)=count x 4 := by exact_mod_cast hii
  rwa [hi']

theorem five_four_unequal {p x : ℕ} (hp : p.Prime) (hp5 : 5<p) (he : 4*x=p+5)
    (hr : p%5=4) : typeICount 4 p x ≠ 2*typeIICount 4 p x := by
  intro h
  have absval := five_four_discrepancy hp hp5 he hr
  have e : (typeICount 4 p x : ℤ) = 2*typeIICount 4 p x := by exact_mod_cast h
  rw [e,sub_self,abs_zero] at absval
  have pos := weight_pos x 1
  omega

/-- At nonsquare p modulo five there are exactly two algebraic candidates
for twice the discrepancy. The formula also covers inputs without a marked factor. -/
theorem five_nonsquare_discrepancy {p x : ℕ} (hp : p.Prime) (hp5 : 5<p) (he : 4*x=p+5)
    (hr : p%5=2 ∨ p%5=3) :
    2*((typeICount 4 p x:ℤ)-2*typeIICount 4 p x) =
      (factorWeight x 1 : ℤ)*(factorWeight x 4 : ℤ) + factorWeight x 1 ∨
    2*((typeICount 4 p x:ℤ)-2*typeIICount 4 p x) =
      (factorWeight x 1 : ℤ)*(factorWeight x 4 : ℤ) - factorWeight x 1 := by
  obtain ⟨hi,hii,hx,hn⟩ := count_classes hp hp5 he
  obtain ⟨bias,nrm⟩ := raw_bias hn
  have hpr : (p:ZMod 5)=2 ∨ (p:ZMod 5)=3 := by
    rw [←ZMod.natCast_mod p 5]
    rcases hr with h|h <;> rw [h] <;> decide
  rcases hpr with h|h
  all_goals
    have ref := reflected (x:=x) (a:=1) (b:=4) (by decide) (by decide) (by rw [hx,h]; decide)
    rw [h] at hi hii
    first | rw [show (2:ZMod 5)^2=4 by decide] at hi | rw [show (3:ZMod 5)^2=4 by decide] at hi
    rw [ref,sub_self,zero_pow (by decide),zero_add] at nrm
    rw [ref] at bias
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp nrm with plus|minus <;> omega

/-- On nonsquare inputs a single factor congruent to four forces the
Type I count strictly above twice the Type II count. -/
theorem five_nonsquare_greater {p x : ℕ} (hp : p.Prime) (hp5 : 5<p) (he : 4*x=p+5)
    (hr : p%5=2 ∨ p%5=3) (hmark : ∃ q∈x.primeFactors, q%5=4) :
    2*typeIICount 4 p x < typeICount 4 p x := by
  have diff := five_nonsquare_discrepancy hp hp5 he hr
  have wt : 0 < (factorWeight x 1 : ℤ) := by exact_mod_cast weight_pos x 1
  have mark : (3:ℤ) ≤ factorWeight x 4 := by exact_mod_cast marked_weight hmark
  have major : 3*(factorWeight x 1:ℤ) ≤ (factorWeight x 1 : ℤ)*factorWeight x 4 := by nlinarith
  omega

theorem second_five_classified {p : ℕ} (hp : p.Prime) (hp5 : 5<p) (hp4 : p%4=3)
    (hmark : ∃ q∈(p/4+2).primeFactors, q%5=4) :
    (typeICount 4 p (p/4+2)=2*typeIICount 4 p (p/4+2) ↔ p%5=1) := by
  have he : 4*(p/4+2)=p+5 := by omega
  by_cases h1 : p%5=1
  · have hh : (p:ZMod 5)=1 := by rw [←ZMod.natCast_mod p 5,h1]; rfl
    have eqn := exact_type_ratio_of_prime_residue_one hp (by decide : 2≤4) (by decide : 0<5) hp5 he hh
    norm_num at eqn
    exact ⟨fun _ => h1,fun _ => eqn⟩
  · have hn : p%5≠0 := by
      intro hz
      have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)
      omega
    by_cases h4 : p%5=4
    · simp [h1,five_four_unequal hp hp5 he h4]
    · have hlt := five_nonsquare_greater hp hp5 he (by omega) hmark
      omega

#print axioms five_four_discrepancy
#print axioms five_four_unequal
#print axioms five_nonsquare_discrepancy
#print axioms five_nonsquare_greater
#print axioms second_five_classified

end ErdosStraus.PrimePositionFiveExact
