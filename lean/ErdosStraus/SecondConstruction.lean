import ErdosStraus.GeometricSixEnds
import ErdosStraus.Construction
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

namespace ErdosStraus

/-- The two-term problem for a denominator equal to one modulo four is
    decided by its prime factors. The forward implication uses the positive
    factorization (4x-m)(4y-m)=m². -/
theorem four_binary_iff_prime_three {m : ℕ} (hm : m % 4 = 1) :
    Egyptian 4 m 2 ↔ ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 4 = 3 := by
  constructor
  · rintro ⟨ds,hlen,hpos,h⟩
    obtain ⟨x,y,rfl⟩ : ∃ x y : ℕ, ds = [x,y] := by
      cases ds with
      | nil => simp at hlen
      | cons x ds =>
        cases ds with
        | nil => simp at hlen
        | cons y ds =>
          have hd : ds = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
          exact ⟨x,y,by rw [hd]⟩
    have hx := hpos x (by simp)
    have hy := hpos y (by simp)
    have hmpos : 0 < m := by omega
    have eqn : 4*x*y=m*x+m*y := by
      simp only [unitSum_cons,unitSum_nil,add_zero,Nat.cast_ofNat] at h
      have hx' : (x : ℚ) ≠ 0 := by positivity
      have hy' : (y : ℚ) ≠ 0 := by positivity
      have hm' : (m : ℚ) ≠ 0 := by positivity
      field_simp at h
      exact_mod_cast (show 4*(x:ℚ)*y=m*x+m*y by linarith only [h])
    have hmx : m ≤ 4*x := by
      by_contra! hlt
      have := Nat.mul_le_mul_right y hlt.le
      have := Nat.mul_pos hmpos hx
      omega
    have hmy : m ≤ 4*y := by
      by_contra! hlt
      have hle := Nat.mul_le_mul_right x hlt.le
      have := Nat.mul_pos hmpos hy
      nlinarith only [hle,eqn,this]
    have fac : (4*x-m)*(4*y-m)=m^2 := by
      zify [hmx,hmy] at eqn ⊢
      nlinarith only [eqn]
    by_contra! hnone
    have one : Geometric.AllPrimeFactorsOne 4 (m^2) := by
      intro q hq hd
      have hd' := hq.dvd_of_dvd_pow hd
      have hne := hnone q hq hd'
      have hq2 : q ≠ 2 := by rintro rfl; omega
      have ho := hq.eq_two_or_odd.resolve_left hq2
      omega
    have hres := Geometric.divisor_residue (by decide : 1<4) (pow_pos hmpos 2) one
      (show 4*x-m ∣ m^2 from ⟨4*y-m,fac.symm⟩)
    omega
  · rintro ⟨q,hq,⟨d,rfl⟩,hq4⟩
    have hd : 0 < d := by by_contra! h; simp [show d=0 by omega] at hm
    let a := (q+1)/4
    have ha : 4*a=q+1 := by dsimp [a]; omega
    have ha' : 0 < a := by omega
    have eqn : (4:ℚ)*a=q+1 := by exact_mod_cast ha
    refine ⟨[a*d,a*q*d],rfl,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      exact ⟨by positivity,by have := hq.pos; positivity⟩
    · simp only [unitSum_cons,unitSum_nil,add_zero,Nat.cast_mul,Nat.cast_ofNat]
      have := hq.pos
      field_simp
      linear_combination eqn

/-- Prescribing the first denominator u=(p+4)/5 leaves a binary fraction
    with denominator p*u. -/
theorem three_with_first_shift_iff_product {p u : ℕ} (hc : p % 20 = 1)
    (hu : 5*u=p+4) :
    (∃ ds : List ℕ, ds.length=2 ∧ (∀ d ∈ ds, 0<d) ∧
      (5:ℚ)/p = unitSum (u::ds)) ↔ ∃ q : ℕ, q.Prime ∧ q∣p*u ∧ q%4=3 := by
  have hup : 0<u := by omega
  have hpp : 0<p := by omega
  have huQ : (5:ℚ)*u=p+4 := by exact_mod_cast hu
  have split : (5:ℚ)/p = 1/u + 4/((p*u:ℕ):ℚ) := by
    push_cast; field_simp; linarith only [huQ]
  have hmod : (p*u)%4=1 := by
    rw [Nat.mul_mod,show p%4=1 by omega,show u%4=1 by omega]
  constructor
  · rintro ⟨ds,hlen,hpos,he⟩
    rw [unitSum_cons,split,add_right_inj] at he
    exact (four_binary_iff_prime_three hmod).mp ⟨ds,hlen,hpos,he⟩
  · intro h
    obtain ⟨ds,hlen,hpos,he⟩ := (four_binary_iff_prime_three hmod).mpr h
    exact ⟨ds,hlen,hpos,by rw [unitSum_cons,split]; exact congrArg (1/(u:ℚ) + ·) he⟩

/-- At a prime p congruent to one modulo twenty, the exact two-term
    completion criterion after the first term 1/u depends on u alone. -/
theorem three_with_first_shift_iff {p u : ℕ} (hp : p.Prime) (hc : p % 20 = 1)
    (hu : 5*u=p+4) :
    (∃ ds : List ℕ, ds.length=2 ∧ (∀ d ∈ ds, 0<d) ∧
      (5:ℚ)/p = unitSum (u::ds)) ↔ ∃ q : ℕ, q.Prime ∧ q∣u ∧ q%4=3 := by
  rw [three_with_first_shift_iff_product hc hu]
  constructor
  · rintro ⟨q,hq,hd,h3⟩
    rcases hq.dvd_mul.mp hd with h|h
    · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
      omega
    · exact ⟨q,hq,h,h3⟩
  · rintro ⟨q,hq,hd,h3⟩
    exact ⟨q,hq,dvd_mul_of_dvd_right hd p,h3⟩

theorem targets_of_first_shift_factor {n u q : ℕ} (hn : n % 20 = 1) (hu : 5*u=n+4)
    (hq : q.Prime) (hd : q∣u) (h3 : q%4=3) :
    Egyptian 5 n 3 ∧ Egyptian 5 n 4 ∧ Egyptian 6 n 5 := by
  obtain ⟨ds,hlen,hpos,he⟩ := (three_with_first_shift_iff_product hn hu).mpr
    ⟨q,hq,dvd_mul_of_dvd_right hd n,h3⟩
  have he3 : Egyptian 5 n 3 := by
    refine ⟨u::ds, by simp [hlen], ?_, he⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · omega
    · exact hpos d hd
  have he4 := egyptian_split (by decide : 0<3) he3
  exact ⟨he3,he4,five_to_six (by omega) he4⟩

/-- The two shifts have different coverage even inside an arbitrarily
    prescribed progression n=1 mod M. Here V=(4n+1)/5 is itself a prime
    congruent to one modulo four, while (n+4)/5 admits the binary completion.
    The constructed n can be taken arbitrarily large. -/
theorem first_shift_separates_in_progression (M L : ℕ) (hM : 0<M) :
    ∃ n V u q : ℕ, L<n ∧ M∣n-1 ∧ 5*V=4*n+1 ∧ V.Prime ∧ V%4=1 ∧
      5*u=n+4 ∧ q.Prime ∧ q∣u ∧ q%4=3 ∧
      Egyptian 5 n 3 ∧ Egyptian 5 n 4 ∧ Egyptian 6 n 5 := by
  -- Select the splitting prime away from the previously prescribed modulus.
  obtain ⟨q,hql,hq,hqres⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (show IsUnit (-1 : ZMod 4) from isUnit_one.neg) (16*M+3)
  have hq3 : q%4=3 := (ZMod.natCast_eq_natCast_iff q 3 4).mp
    (show (q:ZMod 4)=(3:ℕ) by rw [hqres]; decide)
  have hcop : (16*M).Coprime q := (hq.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (by positivity : 0<16*M) h
    omega)).symm
  letI : Fact q.Prime := ⟨hq⟩
  letI : NeZero (16*M*q) := ⟨by have := hq.pos; positivity⟩
  let e := ZMod.chineseRemainder hcop
  have hqnd : ¬ q∣3 := by intro h; have := Nat.le_of_dvd (by decide : 0<3) h; omega
  have h3unit : IsUnit (-(3:ZMod q)) := by
    apply IsUnit.neg
    apply isUnit_iff_ne_zero.mpr
    exact fun h => hqnd ((ZMod.natCast_eq_zero_iff 3 q).mp h)
  have hunit : IsUnit (e.symm (1,-3)) :=
    (Prod.isUnit_iff.mpr ⟨isUnit_one,h3unit⟩).map e.symm.toMonoidHom
  obtain ⟨V,hVL,hV,hres⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit (4*L+1)
  have hboth := congrArg e hres
  rw [map_natCast,e.apply_symm_apply] at hboth
  have hV1 : (V:ZMod (16*M))=1 := congrArg Prod.fst hboth
  have hV3 : (V:ZMod q) = -3 := congrArg Prod.snd hboth
  have hone : 1 ≡ V [MOD 16*M] := (ZMod.natCast_eq_natCast_iff 1 V (16*M)).mp (by simpa using hV1.symm)
  obtain ⟨s,hs⟩ := (Nat.modEq_iff_dvd' (by omega : 1≤V)).mp hone
  let t := M*s
  have hVt : V=1+16*t := by dsimp [t]; rw [mul_assoc] at hs; omega
  let n := 1+20*t
  let u := 1+4*t
  have hn : n%20=1 := by dsimp [n]; omega
  have hu : 5*u=n+4 := by dsimp [n,u]; omega
  have hdiv : q∣V+3 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; rw [hV3]; ring)
  have hprod : V+3=4*u := by dsimp [u]; omega
  rw [hprod] at hdiv
  have hqu : q∣u := (hq.dvd_mul.mp hdiv).resolve_left (by
    intro h; have := Nat.le_of_dvd (by decide : 0<4) h; omega)
  refine ⟨n,V,u,q,?_,?_,?_,hV,?_,hu,hq,hqu,hq3,targets_of_first_shift_factor hn hu hq hqu hq3⟩
  · dsimp [n]; omega
  · refine ⟨20*s,?_⟩
    simp [n,t]; ring
  · dsimp [n]; omega
  · omega

#print axioms four_binary_iff_prime_three
#print axioms three_with_first_shift_iff
#print axioms first_shift_separates_in_progression

end ErdosStraus
