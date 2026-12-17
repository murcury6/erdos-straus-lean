import ErdosStraus.QuadraticDensity
import ErdosStraus.ThirdShiftFamily
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree

namespace ErdosStraus

open QuadraticDensity

private def LocallyPrimitive (B R : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ R → ¬ p ∣ (1+5*B^2)

private theorem no_fixed_prime_of_local {B R : ℕ} (h : LocallyPrimitive B R) :
    ∀ p : ℕ, p.Prime → ∃ j : ℕ, ¬ p ∣ (1+5*(B+R*j)^2) := by
  intro p hp
  by_cases hd : p ∣ R
  · exact ⟨0,by simpa using h p hp hd⟩
  · letI : Fact p.Prime := ⟨hp⟩
    have hr : (R:ZMod p) ≠ 0 := fun hh => hd ((ZMod.natCast_eq_zero_iff ..).mp hh)
    let v := -(B:ZMod p)/(R:ZMod p)
    refine ⟨v.val,fun hj => ?_⟩
    have hz : ((B+R*v.val:ℕ):ZMod p) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      dsimp [v]; field_simp; ring
    have hzero := (ZMod.natCast_eq_zero_iff ..).mpr hj
    push_cast at hzero hz
    rw [ZMod.natCast_zmod_val] at hz
    simp [hz] at hzero

private theorem progressions_with_witnesses (M L : ℕ) (hM : 0 < M) :
    ∃ B R : ℕ, 0 < R ∧ 2*M ∣ B ∧ 2*M ∣ R ∧ LocallyPrimitive B R ∧
      ∃ T : Finset ℕ, T.card = L ∧ ∀ j : ℕ, ∀ q ∈ T, QuadraticWitness 5 1 (B+R*j) q := by
  classical
  induction L with
  | zero =>
    refine ⟨0,2*M,by positivity,dvd_zero _,dvd_refl _,?_,∅,rfl,by simp⟩
    intro p hp _
    simpa using hp.ne_one
  | succ L ih =>
    obtain ⟨B,R,hR,hMB,hMR,hlocal,T,hsize,hT⟩ := ih
    have hunit : IsUnit (17 : ZMod 72) :=
      (ZMod.unitOfCoprime 17 (by decide : Nat.Coprime 17 72)).isUnit
    obtain ⟨q,hqbig,hq,hclass⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit (max R (T.sup id)+9)
    have h72 : q%72 = 17 := (ZMod.natCast_eq_natCast_iff q 17 72).mp hclass
    have hqR : R < q := by omega
    obtain ⟨b,hb⟩ := quadratic_witness_residue 5 1 B R q hR hqR hq (by omega) (by norm_num; omega)
    have hqb := (hb b rfl).2.2
    have hfresh : q ∉ T := by
      intro hh
      have hs : q ≤ T.sup id := Finset.le_sup (f := id) hh
      omega
    refine ⟨B+R*b,R*q,Nat.mul_pos hR hq.pos,dvd_add hMB (dvd_mul_of_dvd_left hMR _),
      dvd_mul_of_dvd_left hMR _,?_,insert q T,by simp [hfresh,hsize],?_⟩
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with hr | hpq
      · intro hbad
        apply hlocal p hp hr
        have hzero := (ZMod.natCast_eq_zero_iff ..).mpr hbad
        have hRz := (ZMod.natCast_eq_zero_iff ..).mpr hr
        apply (ZMod.natCast_eq_zero_iff ..).mp
        push_cast at hzero ⊢
        simpa [hRz] using hzero
      · have heq : p = q := (Nat.dvd_prime hq).mp hpq |>.resolve_left hp.ne_one
        subst p
        intro hbad
        have hd9 : q ∣ 9 := by
          have hs : q ∣ 5*((B+R*b)^2+2) := dvd_mul_of_dvd_right hqb _
          have he : 5*((B+R*b)^2+2) = (1+5*(B+R*b)^2)+9 := by ring
          rw [he] at hs
          exact (Nat.dvd_add_right hbad).mp hs
        have := Nat.le_of_dvd (by decide : 0 < 9) hd9
        omega
    · intro j p hp
      rw [show B+R*b+R*q*j = B+R*(b+q*j) by ring]
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hb _ (by simp)
      · exact hT _ p hp

private theorem completions_of_witness_set {x L : ℕ} (T : Finset ℕ) (hsize : T.card = L)
    (hT : ∀ q ∈ T, QuadraticWitness 5 1 x q) : HasCompletions 5 (1+5*x^2) (x^2+2) L := by
  classical
  choose y z hy _ hr hs using fun q : T =>
    quadratic_witness_expansion (by decide : 0 < 5) (by decide : 0 < 1) (hT q q.property)
  let e : T ↪ (ℕ × ℕ) := ⟨fun q => (y q,z q),by
    intro a b hab
    have hey : y a = y b := congrArg Prod.fst hab
    have hez : z a = z b := congrArg Prod.snd hab
    apply Subtype.ext
    apply Nat.eq_of_mul_eq_mul_right (hy b)
    rw [← hey,hr a,hez,hey,hr b]⟩
  refine ⟨T.attach.map e,by simpa using hsize,?_⟩
  intro u hu
  obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hu
  refine ⟨hy q,?_,by simpa using hs q⟩
  change y q < z q
  rw [← hr q]
  simpa using Nat.mul_lt_mul_of_pos_right (hT q q.property).1.one_lt (hy q)

/-- In every class `x = 0 (mod M)` there is a progression on which each parameter has
L distinct completions with first denominator `x²+2` and both cofactor tests fail.
The quadratic denominator values on this progression have no fixed prime divisor. -/
theorem admissible_progression_many_completions (M L : ℕ) (hM : 0 < M) :
    ∃ B R : ℕ, 0 < R ∧ 2*M ∣ B ∧ 2*M ∣ R ∧
      (∀ j : ℕ, let x := B+R*j
        BothShiftsAvoidThree (1+5*x^2) ∧ HasCompletions 5 (1+5*x^2) (x^2+2) L) ∧
      ∀ p : ℕ, p.Prime → ∃ j : ℕ, ¬ p ∣ (1+5*(B+R*j)^2) := by
  obtain ⟨B,R,hR,hB,hM',hl,T,ht,hT⟩ := progressions_with_witnesses M L hM
  exact ⟨B,R,hR,hB,hM',fun j => ⟨both_shifts_avoid_three_on_quadratic _,
    completions_of_witness_set T ht (hT j)⟩,no_fixed_prime_of_local hl⟩

/-- The progression polynomial is an irreducible quadratic over the rationals. -/
theorem progression_quadratic_irreducible (B R : ℕ) (hR : 0 < R) :
    let G : Polynomial ℚ := 1 + 5*(Polynomial.C (B:ℚ) + Polynomial.C (R:ℚ)*Polynomial.X)^2
    G.natDegree = 2 ∧ Irreducible G := by
  intro G
  have hdeg : G.natDegree = 2 := by
    dsimp [G]
    compute_degree!
    positivity
  refine ⟨hdeg,Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) ?_⟩
  intro x
  change (1 + 5*(Polynomial.C (B:ℚ) + Polynomial.C (R:ℚ)*Polynomial.X)^2).eval x ≠ 0
  simp only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  positivity

/-- The absence of a fixed prime divisor makes the integer polynomial primitive,
so its rational irreducibility gives irreducibility over the integers. -/
theorem progression_quadratic_irreducible_int (B R : ℕ) (hR : 0 < R)
    (hnofixed : ∀ p : ℕ, p.Prime → ∃ j : ℕ, ¬ p ∣ (1+5*(B+R*j)^2)) :
    Irreducible (1 + 5*(Polynomial.C (B:ℤ) + Polynomial.C (R:ℤ)*Polynomial.X)^2 : Polynomial ℤ) := by
  let G : Polynomial ℤ := 1 + 5*(Polynomial.C (B:ℤ) + Polynomial.C (R:ℤ)*Polynomial.X)^2
  have hprim : G.IsPrimitive := by
    refine Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr ?_
    intro m hm
    by_contra hmu
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m.natAbs ≠ 1 from
      fun hh => hmu (Int.isUnit_iff_natAbs_eq.mpr hh))
    obtain ⟨j,hj⟩ := hnofixed p hp
    apply hj
    have he := map_dvd (Polynomial.evalRingHom (j:ℤ)) hm
    have he' : m ∣ 1+5*((B:ℤ)+R*j)^2 := by simpa [G] using he
    exact_mod_cast ((Int.natCast_dvd.mpr hpm).trans he')
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mpr
  simpa [G] using (progression_quadratic_irreducible B R hR).2

#print axioms admissible_progression_many_completions
#print axioms progression_quadratic_irreducible
#print axioms progression_quadratic_irreducible_int

end ErdosStraus
