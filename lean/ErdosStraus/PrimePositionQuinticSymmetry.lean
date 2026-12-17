import ErdosStraus.PrimePositionCubicSymmetry

namespace ErdosStraus.PrimePositionQuinticSymmetry

open Finset ActualDivisorSpectrum PrimePositionCounts PrimePositionCubicSymmetry

variable {h : ℕ} [NeZero h]

omit [NeZero h] in
/-- A character sum over divisors of a square vanishes exactly when the
order condition is met at some local prime power. -/
theorem transform_zero_iff {x : ℕ} (hx : x ≠ 0) (χ : DirichletCharacter ℂ h) :
    transform χ x = 0 ↔ ∃ q ∈ x.primeFactors,
      χ (q:ZMod h) ≠ 1 ∧ χ (q:ZMod h)^(2*x.factorization q+1) = 1 := by
  classical
  have hc : (((x^2).divisors.card : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _,pow_ne_zero 2 hx⟩⟩).ne'
  have zero : transform χ x = 0 ↔ divisorAverage χ x = 0 := by
    change transform χ x = 0 ↔ transform χ x / _ = 0
    simp [hc]
  rw [zero,divisor_average_factors hx,prod_eq_zero_iff]
  apply exists_congr
  intro q
  apply and_congr_right
  intro _
  let z := χ (q:ZMod h)
  let n := 2*x.factorization q+1
  have hn : n ≠ 0 := Nat.succ_ne_zero _
  change (∑ i ∈ range n, z^i)/(n:ℂ)=0 ↔ z≠1 ∧ z^n=1
  rw [div_eq_zero_iff]
  have cn : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [cn,or_false]
  by_cases hz : z=1
  · simp [hz,cn]
  · rw [and_iff_right hz]
    have geom := geom_sum_mul z n
    constructor
    · intro he
      exact sub_eq_zero.mp (by simpa only [he,zero_mul] using geom.symm)
    · intro hp
      have eqn : (∑ i∈range n,z^i)*(z-1)=0 := by rw [geom,hp,sub_self]
      exact (mul_eq_zero.mp eqn).resolve_right (sub_ne_zero.mpr hz)

/-- Multiplying the target by q preserves every divisor count whenever
the order of its unit residue divides the number of local exponents. -/
theorem rotation_of_local_length {x q : ℕ} (hq : q∈x.primeFactors)
    (u : (ZMod h)ˣ) (hu : (q:ZMod h)=u)
    (hpow : u^(2*x.factorization q+1)=1) (a : (ZMod h)ˣ) :
    countAt x a = countAt x (a*u) := by
  have iden (v : (ZMod h)ˣ) := count_by_characters x v
  have eqn : (h.totient:ℂ)*(countAt x a:ℂ)=(h.totient:ℂ)*(countAt x (a*u):ℂ) := by
    rw [show (h.totient:ℂ)*(countAt x a:ℂ)=_ from iden a,
        show (h.totient:ℂ)*(countAt x (a*u):ℂ)=_ from iden (a*u)]
    apply sum_congr rfl
    intro χ _
    by_cases hone : χ (u:ZMod h)=1
    · have huone : χ ((u⁻¹ : (ZMod h)ˣ) : ZMod h)=1 := by simp [hone]
      rw [ZMod.inv_coe_unit a,ZMod.inv_coe_unit (a*u),mul_inv_rev,Units.val_mul,map_mul,huone,one_mul]
    · have vanish : transform χ x=0 := (transform_zero_iff (Nat.mem_primeFactors.mp hq).2.2 χ).mpr
          ⟨q,hq,hu ▸ hone,by rw [hu,← map_pow,← Units.val_pow_eq_pow_val,hpow,Units.val_one,map_one]⟩
      rw [vanish,mul_zero,mul_zero]
  have pos : 0<h.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne h))
  exact_mod_cast (mul_left_cancel₀ (show (h.totient:ℂ)≠0 by exact_mod_cast pos.ne') eqn)

private theorem card_at_neg {m n x : ℕ} [NeZero m] (a : (ZMod m)ˣ)
    (ha : (a:ZMod m)= -(n:ZMod m)) :
    ((x^2).divisors.filter (fun d => m∣d+n)).card = countAt x a := by
  apply congrArg Finset.card
  ext d
  simp only [mem_filter,← ZMod.natCast_eq_zero_iff,Nat.cast_add,ha,eq_neg_iff_add_eq_zero]

/-- A quintic period at gap eleven forces exact doubling in every square class. -/
theorem gap_eleven_type_ratio {k p x q : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hlarge : 11<p) (he : k*x=p+11) (hq : q∈x.primeFactors)
    (hv : 5 ∣ 2*x.factorization q+1) (hqr : (q:ZMod 11)=3 ∨ (q:ZMod 11)=4 ∨ (q:ZMod 11)=5 ∨ (q:ZMod 11)=9)
    (hpr : (p:ZMod 11)=1 ∨ (p:ZMod 11)=3 ∨ (p:ZMod 11)=4 ∨ (p:ZMod 11)=5 ∨ (p:ZMod 11)=9) :
    typeICount k p x=2*typeIICount k p x := by
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  have qUnit : IsUnit (q:ZMod 11) := by rcases hqr with h|h|h|h <;> rw [h] <;> decide
  let u := qUnit.unit
  have uval : (u:ZMod 11)=(q:ZMod 11) := qUnit.unit_spec
  have u5 : u^5=1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,uval,Units.val_one]
    rcases hqr with h|h|h|h <;> rw [h] <;> decide
  have px : (k:ZMod 11)*x=p := by
    simpa [show (11:ZMod 11)=0 by decide] using congrArg (fun b : ℕ => (b:ZMod 11)) he
  have pn : (p:ZMod 11)≠0 := by rcases hpr with h|h|h|h|h <;> rw [h] <;> decide
  have xn : (x:ZMod 11)≠0 := fun h => pn (by simpa [h] using px.symm)
  have hperiod : u^(2*x.factorization q+1)=1 := by
    obtain ⟨e,he⟩ := hv
    rw [he,pow_mul,u5,one_pow]
  let a := (isUnit_iff_ne_zero.mpr xn).neg.unit
  have aval : (a:ZMod 11)= -(x:ZMod 11) := IsUnit.unit_spec _
  have squareClasses : ∀ u p : ZMod 11, (u=3 ∨ u=4 ∨ u=5 ∨ u=9) →
      (p=1 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=9) → ∃ i : Fin 5, u^i.val=p := by decide +kernel
  obtain ⟨i,hi⟩ := squareClasses q p hqr hpr
  have step (m : ℕ) : countAt x a=countAt x (a*u^m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,← mul_assoc]; exact ih.trans (rotation_of_local_length hq u uval.symm hperiod _)
  have classI : ((a*u^i.val : (ZMod 11)ˣ) : ZMod 11) = -((p*x : ℕ):ZMod 11) := by
    rw [Units.val_mul,Units.val_pow_eq_pow_val,aval,uval,hi,Nat.cast_mul]
    ring
  have ii := typeII_exact hp hk (show 0<11 by decide) hlarge he
  norm_num at ii
  rw [typeI_exact hp hk (by decide : 0<11) hlarge he,ii]
  exact (card_at_neg (a*u^i.val) classI).trans ((step i.val).symm.trans (card_at_neg a aval).symm)

#print axioms transform_zero_iff
#print axioms rotation_of_local_length
#print axioms gap_eleven_type_ratio

end ErdosStraus.PrimePositionQuinticSymmetry
