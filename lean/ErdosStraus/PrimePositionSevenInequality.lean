import ErdosStraus.PrimePositionCubicSymmetry

namespace ErdosStraus.PrimePositionSevenInequality

open Finset ArithmeticFunction PrimePositionCounts PrimePositionCubicSymmetry

private def sign (a : ZMod 7) : ℤ :=
  if a=0 then 0 else if a=1 ∨ a=2 ∨ a=4 then 1 else -1

private theorem sign_mul : ∀ a b : ZMod 7, sign (a*b) = sign a * sign b := by decide +kernel

private theorem sign_pow (a : ZMod 7) (e : ℕ) : sign (a^e) = sign a ^ e := by
  induction e with
  | zero => rw [pow_zero,pow_zero]; decide
  | succ e ih => rw [pow_succ,sign_mul,ih,pow_succ]

private def character : ArithmeticFunction ℤ := ⟨fun n => sign (n:ZMod 7),by decide⟩

private theorem multiplicative : character.IsMultiplicative := by
  refine ⟨by decide,fun {m n} _ => ?_⟩
  change sign ((m*n:ℕ):ZMod 7)=_
  rw [Nat.cast_mul,sign_mul]
  rfl

/-- The integer bias contributed by prime factors in the three nonzero
square residue classes modulo seven. -/
def sevenBias (x : ℕ) : ℕ :=
  ∏ q∈x.primeFactors, if (q:ZMod 7)=1 ∨ (q:ZMod 7)=2 ∨ (q:ZMod 7)=4
    then 2*x.factorization q+1 else 1

private theorem signed_sum {x : ℕ} (hx : x≠0) (hx7 : (x:ZMod 7)≠0) :
    (∑ d∈(x^2).divisors, sign (d:ZMod 7)) = (sevenBias x:ℤ) := by
  let G := character * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)
  have hm : G.IsMultiplicative := multiplicative.mul isMultiplicative_zeta.natCast
  have eval (n : ℕ) : G n = ∑ d∈n.divisors,sign (d:ZMod 7) := by
    rw [show G=character * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) from rfl,
      coe_mul_zeta_apply]
    rfl
  rw [←eval,hm.multiplicative_factorization _ (pow_ne_zero 2 hx)]
  unfold Finsupp.prod sevenBias
  rw [Nat.support_factorization,Nat.primeFactors_pow x (by decide),Nat.cast_prod]
  apply prod_congr rfl
  intro q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  have q7 : (q:ZMod 7)≠0 := by
    intro hz
    exact hx7 ((ZMod.natCast_eq_zero_iff ..).mpr (((ZMod.natCast_eq_zero_iff ..).mp hz).trans
      (Nat.dvd_of_mem_primeFactors hq)))
  dsimp only
  rw [eval,Nat.sum_divisors_prime_pow hp,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  simp only [Nat.cast_pow,sign_pow]
  by_cases b : (q:ZMod 7)=1 ∨ (q:ZMod 7)=2 ∨ (q:ZMod 7)=4
  · simp [sign,q7,b]
  · simp [sign,q7,b,neg_one_geom_sum]

private def count (x : ℕ) (a : ZMod 7) : ℕ :=
  ((x^2).divisors.filter fun d : ℕ => (d:ZMod 7)=a).card

private theorem same_count {x q : ℕ} (hq : q∈x.primeFactors)
    (hv : x.factorization q=1) (hqr : (q:ZMod 7)=2 ∨ (q:ZMod 7)=4)
    {a b : ZMod 7} (ha : a≠0) (hab : sign a=sign b) : count x a=count x b := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have lookup : ∀ g a b : ZMod 7, (g=2 ∨ g=4) → sign a=sign b →
      ∃ i : Fin 3, a*g^i.val=b := by decide +kernel
  obtain ⟨i,hi⟩ := lookup q a b hqr hab
  have qunit : IsUnit (q:ZMod 7) := by rcases hqr with h|h <;> rw [h] <;> decide
  let u := qunit.unit
  have uval : (u:ZMod 7)=(q:ZMod 7) := qunit.unit_spec
  have u3 : u^3=1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,uval,Units.val_one]
    rcases hqr with h|h <;> rw [h] <;> decide
  let v := (isUnit_iff_ne_zero.mpr ha).unit
  have vval : (v:ZMod 7)=a := IsUnit.unit_spec _
  have step (n : ℕ) : countAt x v=countAt x (v*u^n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,←mul_assoc]; exact ih.trans (cubic_rotation hq hv u uval.symm u3 _)
  have vb : ((v*u^i.val : (ZMod 7)ˣ) : ZMod 7) = b := by
    rw [Units.val_mul,Units.val_pow_eq_pow_val,vval,uval,hi]
  have rot := step i.val
  change count x (v:ZMod 7) = count x ((v*u^i.val : (ZMod 7)ˣ) : ZMod 7) at rot
  simpa only [vval,vb] using rot

private theorem partition (x : ℕ) :
    (∑ d∈(x^2).divisors,sign (d:ZMod 7))=∑ a : ZMod 7, (count x a:ℤ)*sign a := by
  classical
  simp only [count,Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

private theorem partition_card (x : ℕ) : (x^2).divisors.card=∑ a : ZMod 7, count x a := by
  simp only [count,Finset.card_filter]
  rw [sum_comm]
  simp

private theorem card_at_neg (x n : ℕ) :
    ((x^2).divisors.filter (fun d => 7∣d+n)).card = count x (-(n:ZMod 7)) := by
  apply congrArg Finset.card
  ext d
  simp only [mem_filter,←ZMod.natCast_eq_zero_iff,Nat.cast_add,eq_neg_iff_add_eq_zero]

/-- At the second first denominator for 4/p, nonsquare residue of p places
the two target divisor classes on opposite sides of the exact quadratic
bias. One prime of exponent one and nontrivial square residue makes
all three counts in each coset equal. -/
private theorem two_counts {p x q : ℕ} (hp : p.Prime) (hlarge : 7<p)
    (he : 4*x=p+7) (hq : q∈x.primeFactors) (hv : x.factorization q=1)
    (hqr : (q:ZMod 7)=2 ∨ (q:ZMod 7)=4)
    (hpr : (p:ZMod 7)=3 ∨ (p:ZMod 7)=5 ∨ (p:ZMod 7)=6) :
    3*(2*(typeIICount 4 p x:ℤ)-(typeICount 4 p x:ℤ))=(sevenBias x:ℤ) ∧
      3*(2*typeIICount 4 p x+typeICount 4 p x)=(x^2).divisors.card := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have px : (4:ZMod 7)*x=p := by
    simpa [show (7:ZMod 7)=0 by decide] using congrArg (fun b : ℕ => (b:ZMod 7)) he
  have classes : ∀ P X : ZMod 7, (P=3 ∨ P=5 ∨ P=6) → 4*X=P →
      X≠0 ∧ sign (-X)=1 ∧ sign (-(P*X)) = -1 := by decide +kernel
  obtain ⟨xn,sa,sb⟩ := classes p x hpr px
  let A := count x (-(x:ZMod 7))
  let B := count x (-((p:ZMod 7)*x))
  let s := fun a : ZMod 7 => count x a
  have eqA (a : ZMod 7) (ha : a≠0) (h : sign a=1) : s a=A :=
    same_count hq hv hqr ha (h.trans sa.symm)
  have eqB (a : ZMod 7) (ha : a≠0) (h : sign a = -1) : s a=B :=
    same_count hq hv hqr ha (h.trans sb.symm)
  have htot := partition x
  rw [signed_sum (Nat.mem_primeFactors.mp hq).2.2 xn] at htot
  change (sevenBias x:ℤ)=∑ a : ZMod 7, (s a:ℤ)*sign a at htot
  have univ7 : (univ : Finset (ZMod 7))={0,1,2,3,4,5,6} := by decide
  have ht := partition_card x
  change _=∑ a : ZMod 7, s a at ht
  rw [univ7] at ht
  repeat' rw [sum_insert (by decide)] at ht
  rw [sum_singleton] at ht
  have e0 : s 0=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hd,hz⟩ := mem_filter.mp hd
    have dv := ((ZMod.natCast_eq_zero_iff ..).mp hz).trans (Nat.dvd_of_mem_divisors hd)
    exact (pow_ne_zero 2 xn) (by simpa using (ZMod.natCast_eq_zero_iff ..).mpr dv)
  rw [univ7] at htot
  repeat' rw [sum_insert (by decide)] at htot
  rw [sum_singleton] at htot
  simp only [show sign 0=0 by decide,show sign 1=1 by decide,show sign 2=1 by decide,
    show sign 3=(-1) by decide,show sign 4=1 by decide,show sign 5=(-1) by decide,
    show sign 6=(-1) by decide,mul_one,mul_zero,mul_neg] at htot
  have hI := typeI_exact hp (by decide : 2≤4) (by decide : 0<7) hlarge he
  have hII := typeII_exact hp (by decide : 2≤4) (by decide : 0<7) hlarge he
  change typeICount 4 p x = ((x^2).divisors.filter fun d => 7∣d+p*x).card at hI
  rw [card_at_neg,Nat.cast_mul] at hI
  change 2*typeIICount 4 p x+(if 7∣2 then 1 else 0)=((x^2).divisors.filter fun d => 7∣d+x).card at hII
  norm_num [card_at_neg] at hII
  change typeICount 4 p x=B at hI
  change 2*typeIICount 4 p x=A at hII
  have e1 := eqA 1 (by decide) (by decide)
  have e2 := eqA 2 (by decide) (by decide)
  have e4 := eqA 4 (by decide) (by decide)
  have e3 := eqB 3 (by decide) (by decide)
  have e5 := eqB 5 (by decide) (by decide)
  have e6 := eqB 6 (by decide) (by decide)
  constructor <;> omega

theorem gap_seven_exact_bias {p x q : ℕ} (hp : p.Prime) (hlarge : 7<p)
    (he : 4*x=p+7) (hq : q∈x.primeFactors) (hv : x.factorization q=1)
    (hqr : (q:ZMod 7)=2 ∨ (q:ZMod 7)=4)
    (hpr : (p:ZMod 7)=3 ∨ (p:ZMod 7)=5 ∨ (p:ZMod 7)=6) :
    3*(2*(typeIICount 4 p x:ℤ)-(typeICount 4 p x:ℤ))=(sevenBias x:ℤ) :=
  (two_counts hp hlarge he hq hv hqr hpr).1

/-- The contribution of all primes outside the three square classes to the
divisor count of x². -/
def nonsquareDivisorCount (x : ℕ) : ℕ :=
  ∏ q∈x.primeFactors, if (q:ZMod 7)=1 ∨ (q:ZMod 7)=2 ∨ (q:ZMod 7)=4
    then 1 else 2*x.factorization q+1

private theorem split_divisor_count {x : ℕ} (hx : x≠0) :
    (x^2).divisors.card=sevenBias x*nonsquareDivisorCount x := by
  rw [sevenBias,nonsquareDivisorCount,← prod_mul_distrib,Nat.card_divisors (pow_ne_zero 2 hx),
    Nat.primeFactors_pow _ (by decide)]
  apply prod_congr rfl
  intro q _
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  split <;> simp

/-- On nonsquare prime inputs the exact normalized ratio depends only on
the exponents of the nonsquare prime factors of x. -/
theorem gap_seven_nonsquare_ratio {p x q : ℕ} (hp : p.Prime) (hlarge : 7<p)
    (he : 4*x=p+7) (hq : q∈x.primeFactors) (hv : x.factorization q=1)
    (hqr : (q:ZMod 7)=2 ∨ (q:ZMod 7)=4)
    (hpr : (p:ZMod 7)=3 ∨ (p:ZMod 7)=5 ∨ (p:ZMod 7)=6) :
    ((typeICount 4 p x:ℚ)/(2*(typeIICount 4 p x:ℚ))) =
      ((nonsquareDivisorCount x:ℚ)-1)/(nonsquareDivisorCount x+1:ℚ) := by
  obtain ⟨subtr,total⟩ := two_counts hp hlarge he hq hv hqr hpr
  rw [split_divisor_count (Nat.mem_primeFactors.mp hq).2.2] at total
  have hsub : 3*(2*(typeIICount 4 p x:ℚ)-typeICount 4 p x) = sevenBias x := by exact_mod_cast subtr
  have htot : 3*(2*(typeIICount 4 p x:ℚ)+typeICount 4 p x)=
      (sevenBias x:ℚ)*nonsquareDivisorCount x := by exact_mod_cast total
  have hb : 0<sevenBias x := by apply prod_pos; intro q hq; split <;> omega
  have hi : 0<typeIICount 4 p x := by omega
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  linarith only [htot,congrArg (·*(nonsquareDivisorCount x:ℚ)) hsub]

theorem gap_seven_typeI_lt_twice_typeII {p x q : ℕ} (hp : p.Prime) (hlarge : 7<p)
    (he : 4*x=p+7) (hq : q∈x.primeFactors) (hv : x.factorization q=1)
    (hqr : (q:ZMod 7)=2 ∨ (q:ZMod 7)=4)
    (hpr : (p:ZMod 7)=3 ∨ (p:ZMod 7)=5 ∨ (p:ZMod 7)=6) :
    typeICount 4 p x<2*typeIICount 4 p x := by
  have h := gap_seven_exact_bias hp hlarge he hq hv hqr hpr
  have pos : 0<sevenBias x := by
    apply Finset.prod_pos
    intro a ha
    split <;> omega
  omega

#print axioms gap_seven_exact_bias
#print axioms gap_seven_nonsquare_ratio
#print axioms gap_seven_typeI_lt_twice_typeII

end ErdosStraus.PrimePositionSevenInequality
