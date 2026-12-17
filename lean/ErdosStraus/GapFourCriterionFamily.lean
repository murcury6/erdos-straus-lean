import ErdosStraus.GapFourCriterion
import ErdosStraus.CompositeShiftFrontier
import ErdosStraus.QuadraticRatioClusters
import ErdosStraus.QuadraticAlmostPrimes
import Mathlib.NumberTheory.SumTwoSquares

namespace ErdosStraus.GapFour

open BinomialShift Polynomial

/-- If the gap-four completion fails at a prime, the prime is represented
by the shifted integral quadratic form 5(x²+y²)−4. -/
theorem failure_implies_shifted_sum_of_squares {p T : ℕ} (hp : p.Prime) (h : p%20=1)
    (hT : 5*T=p+4) (hf : ¬ CompositeShift.WithFirst 5 p T) :
    ∃ x y : ℕ, p+4=5*(x^2+y^2) := by
  have hno := (three_with_first_shift_iff hp h hT).not.mp hf
  obtain ⟨x,y,hxy⟩ := (Nat.eq_sq_add_sq_iff (n:=T)).mpr (fun {q} hq hr => by
    have hd : ¬ q∣T := fun hd => hno ⟨q,hq,hd,hr⟩
    rw [padicValNat.eq_zero_of_not_dvd hd]
    exact Even.zero)
  exact ⟨x,y,hT.symm.trans (congrArg (5*·) hxy)⟩

/-- A primitive sum of two squares cannot supply a prime in class three.
For a prime denominator that is enough to rule out every gap-four completion. -/
theorem no_first_of_primitive_sum_of_squares {p x y : ℕ} (hp : p.Prime)
    (h : p%20=1) (hu : 5*(x^2+y^2)=p+4) (hxy : x.Coprime y) :
    ¬CompositeShift.WithFirst 5 p (x^2+y^2) := by
  intro hw
  obtain ⟨q,hq,hd,h3⟩ := (three_with_first_shift_iff hp h hu).mp hw
  exact (hq.mod_four_ne_three_of_dvd_isSquare_neg_one hd
    (ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl hxy)) h3

def gapFourFamily (u : ℕ) : ℕ := 1800*u^2+60*u+1
def gapFourFirst (u : ℕ) : ℕ := 360*u^2+12*u+1

private theorem family_gap (u : ℕ) : 5*gapFourFirst u=gapFourFamily u+4 := by
  dsimp [gapFourFirst,gapFourFamily]; ring

/-- Both the input and its arithmetically first possible denominator are
primitive odd norms. This excludes this denominator for the whole sequence. -/
theorem gapFourFamily_no_minimum (u : ℕ) :
    5*gapFourFirst u=gapFourFamily u+4 ∧
      ¬CompositeShift.WithFirst 5 (gapFourFamily u) (gapFourFirst u) := by
  refine ⟨family_gap u,?_⟩
  intro hw
  have hn : gapFourFamily u%20=1 := by dsimp [gapFourFamily]; omega
  obtain ⟨q,hq,hdiv,h3⟩ := (three_with_first_shift_iff_product hn (family_gap u)).mp hw
  have hc (v : ℕ) : (1+v).Coprime v := Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
  have ha : IsSquare (-1 : ZMod (gapFourFamily u)) :=
    ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime
      (show gapFourFamily u=(1+30*u)^2+(30*u)^2 by dsimp [gapFourFamily]; ring) (hc _)
  have hc3 : (1+6*u).Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have hc18 : (1+6*u).Coprime (18*u) := by
    rw [show 18*u=3*(6*u) by ring]
    exact hc3.mul_right (hc _)
  have hb : IsSquare (-1 : ZMod (gapFourFirst u)) :=
    ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime
      (show gapFourFirst u=(1+6*u)^2+(18*u)^2 by dsimp [gapFourFirst]; ring) hc18
  rcases hq.dvd_mul.mp hdiv with hd|hd
  · exact hq.mod_four_ne_three_of_dvd_isSquare_neg_one hd ha h3
  · exact hq.mod_four_ne_three_of_dvd_isSquare_neg_one hd hb h3

/-- The obstruction lies on a genuinely irreducible rational quadratic even
after restricting to multiples of an arbitrary prescribed modulus. -/
theorem gapFourFamily_irreducible (M : ℕ) (hM : 0<M) :
    Irreducible (1800*(C (M:ℚ)*X)^2+60*(C (M:ℚ)*X)+1 : ℚ[X]) := by
  let P : ℚ[X] := 1800*(C (M:ℚ)*X)^2+60*(C (M:ℚ)*X)+1
  have hdeg : P.natDegree=2 := by dsimp [P]; compute_degree!; positivity
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg] : P.natDegree∈Finset.Icc 1 3)
  intro x
  change P.eval x ≠ 0
  simp [P]
  nlinarith only [sq_nonneg (60*(M:ℚ)*x+1)]

/-- At multiples of M every input lies in class one mod M. Each arithmetic
minimum fails, but a bounded larger gap gives many squarefree ratios outside
every prescribed logarithmic exceptional set. -/
theorem gapFourFamily_residual_clusters (M : ℕ) (hM : 0<M) (H : ℝ) (hH : 0<H) :
    (∀ j, gapFourFamily (M*j) ≡ 1 [MOD M] ∧
      ¬CompositeShift.WithFirst 5 (gapFourFamily (M*j)) (gapFourFirst (M*j))) ∧
    LogRatioRich 5 (fun j => gapFourFamily (M*j)) H := by
  constructor
  · intro j
    refine ⟨?_,(gapFourFamily_no_minimum _).2⟩
    unfold gapFourFamily
    calc
      1800*(M*j)^2+60*(M*j)+1 ≡ 1800*0^2+60*0+1 [MOD M] :=
        ((Nat.ModEq.refl 1800).mul ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M j)).pow 2)).add
          ((Nat.ModEq.refl 60).mul (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M j))) |>.add_right 1
      _ = 1 := by norm_num
  · let P : ℤ[X] := 1800*X^2+60*X+1
    have hdeg : P.natDegree=2 := by dsimp [P]; compute_degree!
    have hl : 0<P.leadingCoeff := by
      rw [Polynomial.leadingCoeff,hdeg]; dsimp [P]; norm_num [coeff_X_pow,coeff_X,coeff_one]
    have hd : (P.coeff 1)^2≠4*P.coeff 2*P.coeff 0 := by dsimp [P]; norm_num [coeff_X_pow,coeff_X,coeff_one]
    have h := quadratic_polynomial_logRatioRich P 5 0 M (by decide) hM hdeg hl hd H hH
    simpa [P,gapFourFamily] using h

#print axioms failure_implies_shifted_sum_of_squares
#print axioms no_first_of_primitive_sum_of_squares
#print axioms gapFourFamily_irreducible
#print axioms gapFourFamily_no_minimum
#print axioms gapFourFamily_residual_clusters

end ErdosStraus.GapFour
