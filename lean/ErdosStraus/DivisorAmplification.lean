import ErdosStraus.Basic
import ErdosStraus.ConstructionDistinct
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

namespace ErdosStraus

/-- The usual binary factorization, with its first denominator retained.
The complementary divisor automatically has the required residue. -/
theorem binary_from_square_divisor {c N D : ℕ} (hc : 0 < c) (hN : 0 < N)
    (hcop : N.Coprime c) (hd : D ∣ N^2) (hres : (D : ZMod c) = -(N : ZMod c)) :
    ∃ x y : ℕ, c*x = N+D ∧ 0 < x ∧ 0 < y ∧ (c : ℚ)/N = 1/x + 1/y := by
  obtain ⟨F, hF⟩ := hd
  have hunit := (ZMod.isUnit_iff_coprime N c).mpr hcop
  have hcast : (N : ZMod c)^2 = (D : ZMod c)*F := by
    simpa only [Nat.cast_pow, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod c) hF
  rw [hres] at hcast
  have hf : (F : ZMod c) = -(N : ZMod c) := by
    apply hunit.mul_left_cancel
    linear_combination hcast
  have hdx := (ZMod.natCast_eq_zero_iff (N+D) c).mp (by push_cast; rw [hres]; simp)
  have hfy := (ZMod.natCast_eq_zero_iff (N+F) c).mp (by push_cast; rw [hf]; simp)
  obtain ⟨x, hx⟩ := hdx
  obtain ⟨y, hy⟩ := hfy
  have hxpos : 0 < x := by by_contra! hz; simp [show x=0 by omega] at hx; omega
  have hypos : 0 < y := by by_contra! hz; simp [show y=0 by omega] at hy; omega
  have cross : c*x*y = N*(x+y) := by
    apply Nat.eq_of_mul_eq_mul_left hc
    calc
      c*(c*x*y) = (c*x)*(c*y) := by ring
      _ = (N+D)*(N+F) := by rw [← hx, ← hy]
      _ = N*((N+D)+(N+F)) := by nlinarith only [hF]
      _ = c*(N*(x+y)) := by rw [hx, hy]; ring
  refine ⟨x,y,hx.symm,hxpos,hypos,?_⟩
  have hcross : (c : ℚ)*x*y = N*(x+y) := by exact_mod_cast cross
  field_simp
  linarith only [hcross]

/-- Suppose N=R*S with coprime factors and the divisors of S represent every unit
modulo c. Each divisor of R² yields an ordered binary expansion of c/N with
a different first denominator. The construction works for composite c. -/
theorem many_binary_completions_of_residue_divisors {c R S : ℕ}
    (hc : 0 < c) (hR : 0 < R) (hS : 0 < S) (hRS : R.Coprime S)
    (hN : (R*S).Coprime c)
    (cover : ∀ u : (ZMod c)ˣ, ∃ s : ℕ, s ∣ S ∧ (s : ZMod c) = u) :
    ∃ x : (R^2).divisors → ℕ, Function.Injective x ∧
      ∀ d, ∃ y : ℕ, 0 < x d ∧ 0 < y ∧
        (c : ℚ)/((R*S : ℕ) : ℚ) = 1/(x d : ℚ) + 1/(y : ℚ) := by
  classical
  let N := R*S
  have hr : R.Coprime c := hN.of_dvd_left (dvd_mul_right R S)
  have hd (d : (R^2).divisors) : d.val ∣ R^2 := Nat.dvd_of_mem_divisors d.prop
  let uN := ZMod.unitOfCoprime N hN
  let ud (d : (R^2).divisors) := ZMod.unitOfCoprime d.val
    ((hr.pow_left 2).of_dvd_left (hd d))
  choose s hs hres using fun d : (R^2).divisors => cover ((-uN) * (ud d)⁻¹)
  let D (d : (R^2).divisors) := d.val * s d
  have hcorrect (d : (R^2).divisors) : (D d : ZMod c) = -(N : ZMod c) := by
    have eqU : ud d * ((-uN) * (ud d)⁻¹) = -uN := by
      rw [mul_comm (-uN), ← mul_assoc, mul_inv_cancel, one_mul]
    calc
      _ = (ud d : ZMod c) * (s d : ZMod c) := by simp [D, ud]
      _ = ((ud d * ((-uN) * (ud d)⁻¹) : (ZMod c)ˣ) : ZMod c) := by rw [hres d]; rfl
      _ = _ := congrArg Units.val eqU
  have hdiv (d : (R^2).divisors) : D d ∣ N^2 := by
    have hs2 : s d ∣ S^2 := (hs d).trans (dvd_pow_self S (by decide))
    simpa [D, N, mul_pow] using Nat.mul_dvd_mul (hd d) hs2
  have hNpos : 0 < N := Nat.mul_pos hR hS
  choose x y hxy hxpos hypos hsum using fun d : (R^2).divisors =>
    binary_from_square_divisor hc hNpos hN (hdiv d) (hcorrect d)
  refine ⟨x, ?_, fun d => ⟨y d,hxpos d,hypos d,hsum d⟩⟩
  intro a b e
  have hD : D a = D b :=
    Nat.add_left_cancel ((hxy a).symm.trans ((congrArg (c*·) e).trans (hxy b)))
  have recover (a b : (R^2).divisors) (eqD : D a = D b) : a.val ∣ b.val := by
    have hcop : a.val.Coprime (s b) := (hRS.pow_left 2).of_dvd (hd a) (hs b)
    apply hcop.dvd_of_dvd_mul_right
    change a.val ∣ D b
    rw [← eqD]
    exact dvd_mul_right a.val (s a)
  exact Subtype.ext (Nat.dvd_antisymm (recover a b hD) (recover b a hD.symm))

#print axioms many_binary_completions_of_residue_divisors

/-- A fixed initial term and a binary remainder produce distinct unordered quartets.
Doubling the variable first binary denominator and using it twice makes it recoverable
from the multiset after the fixed initial term is removed. -/
theorem many_quartets_after_fixed_term {k n u c R S : ℕ} (hu : 0 < u)
    (hc : 0 < c) (hR : 0 < R) (hS : 0 < S) (hRS : R.Coprime S)
    (hN : (R*S).Coprime c)
    (split : (k : ℚ)/n = 1/u + (c : ℚ)/((R*S : ℕ) : ℚ))
    (cover : ∀ a : (ZMod c)ˣ, ∃ s : ℕ, s ∣ S ∧ (s : ZMod c) = a) :
    HasDistinctExpansions k n 4 (R^2).divisors.card := by
  classical
  obtain ⟨x, hxin, hxy⟩ := many_binary_completions_of_residue_divisors hc hR hS hRS hN cover
  choose y hx hy hsum using hxy
  let e := (R^2).divisors.equivFin.symm
  let F (i : Fin (R^2).divisors.card) := [u,2*x (e i),2*x (e i),y (e i)]
  refine ⟨F, ?_, ?_⟩
  · intro i
    refine ⟨rfl, ?_, ?_⟩
    · simp only [F, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hu, by have := hx (e i); omega, by have := hx (e i); omega, hy (e i)⟩
    · rw [split, hsum (e i), unit_split (x (e i))]
      simp only [F, unitSum_cons, unitSum_nil, add_zero, Nat.cast_mul, Nat.cast_ofNat]
      ring
  · intro i j h
    have hpair : [2*x (e i),2*x (e i),y (e i)].Perm [2*x (e j),2*x (e j),y (e j)] := h.cons_inv
    apply e.injective
    apply hxin
    by_contra hne
    have hdiff : 2*x (e j) ≠ 2*x (e i) := by omega
    have hcount := hpair.count_eq (2*x (e i))
    simp only [List.count_cons, List.count_nil, beq_iff_eq, hdiff,
      if_true, if_false, zero_add, add_zero] at hcount
    split_ifs at hcount <;> omega

/-- Specialization to the quadratic input with the first denominator d(x²+2).
The binary remainder is reduced before applying the divisor construction. -/
theorem quadratic_many_quartets_of_residue_divisors (k d x : ℕ) (hk : 0 < k) (hd : 0 < d) :
    let n := 1+k*d*x^2
    let u := d*(x^2+2)
    let c := 2*k*d-1
    let N := n*u
    let g := c.gcd N
    ∀ R S : ℕ, 0 < R → 0 < S → R.Coprime S → R*S = N/g →
      (∀ a : (ZMod (c/g))ˣ, ∃ s : ℕ, s ∣ S ∧ (s : ZMod (c/g)) = a) →
      HasDistinctExpansions k n 4 (R^2).divisors.card := by
  intro n u c N g R S hR hS hRS hfac cover
  have hn : 0 < n := by dsimp [n]; omega
  have hu : 0 < u := Nat.mul_pos hd (by omega)
  have hkd := Nat.mul_pos hk hd
  have hc : 0 < c := by dsimp [c]; rw [mul_assoc]; omega
  have hN := Nat.mul_pos hn hu
  have hg : 0 < g := Nat.gcd_pos_of_pos_left N hc
  have hg1 : g ∣ c := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ N := Nat.gcd_dvd_right _ _
  have hc' : 0 < c/g := Nat.div_pos (Nat.le_of_dvd hc hg1) hg
  have hcop : (R*S).Coprime (c/g) := by
    rw [hfac]
    exact (Nat.coprime_div_gcd_div_gcd hg).symm
  apply many_quartets_after_fixed_term hu hc' hR hS hRS hcop _ cover
  have diff : k*u = n+c := by
    calc
      k*u = k*d*x^2 + 2*(k*d) := by dsimp [u]; ring
      _ = n+c := by dsimp [n,c]; rw [show 2*k*d=2*(k*d) by ring]; omega
  have eq₁ : ((c/g : ℕ) : ℚ)*g = c := by exact_mod_cast Nat.div_mul_cancel hg1
  have eq₂ : ((R*S : ℕ) : ℚ)*g = N := by exact_mod_cast (hfac ▸ Nat.div_mul_cancel hg2)
  have hnq : (N : ℚ) = n*u := by dsimp [N]; push_cast; rfl
  have hdq : (k : ℚ)*u = n+c := by exact_mod_cast diff
  have hRSpos := Nat.mul_pos hR hS
  have hquot : ((c/g : ℕ) : ℚ)/((R*S : ℕ) : ℚ) = c/(N : ℚ) := by
    apply (div_eq_div_iff (by positivity) (by exact_mod_cast hN.ne')).mpr
    rw [← eq₁, ← eq₂]; ring
  rw [hquot, hnq]
  field_simp
  linarith only [hdq]

#print axioms quadratic_many_quartets_of_residue_divisors

end ErdosStraus
