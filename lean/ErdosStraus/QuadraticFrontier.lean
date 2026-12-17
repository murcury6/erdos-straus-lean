import ErdosStraus.QuadraticCoverage
import ErdosStraus.QuadraticDensity

namespace ErdosStraus

open Filter Topology QuadraticDensity

/-- On one progression inside the multiples of any prescribed modulus, both cofactor
tests and all proposed four-denominator formulas fail at every parameter. For every
fixed L, a density-one set of parameters on this same progression nevertheless has
L distinct three-term completions with the prescribed first denominator `x² + 2`.
The progression is independent of L. -/
theorem density_one_many_outside_menu {k : ℕ} (F : Fin k → QuadraticFourTemplate)
    (e : Fin k → Fin 4 → ℕ → ℝ) (he : ∀ a i, Tendsto (e a i) atTop (𝓝 0))
    (M : ℕ) (hM : 0 < M) :
    ∃ D t₀ : ℕ, 0 < D ∧ M ∣ D ∧
      (∀ j : ℕ, let x := D*(t₀+j)
        BothShiftsAvoidThree (1+5*x^2) ∧
          ∀ a, ¬ QuadraticFourWorksAt (fun i n => (F a).value i n + e a i n) x) ∧
      ∀ L : ℕ, DensityOne (fun j => let x := D*(t₀+j)
        HasCompletions 5 (1+5*x^2) (x^2+2) L) := by
  obtain ⟨D,hD,hMD,hevent⟩ := progression_eventually_outside_menu F e he M hM
  obtain ⟨t₀,ht⟩ := eventually_atTop.mp hevent
  refine ⟨D,t₀,hD,hMD,fun j => ⟨both_shifts_avoid_three_on_quadratic _,ht _ (by omega)⟩,?_⟩
  intro L
  simpa only [Nat.mul_add,Nat.mul_one,Nat.one_mul] using
    density_one_many_fixed_first 5 1 (D*t₀) D L (by decide) (by decide) hD

/-- Specialization to rational functions in polynomial-division form. -/
theorem density_one_many_outside_rational_menu {k : ℕ} (F : Fin k → QuadraticFourTemplate)
    (r q : Fin k → Fin 4 → Polynomial ℝ) (hdeg : ∀ a i, (r a i).degree < (q a i).degree)
    (M : ℕ) (hM : 0 < M) :
    ∃ D t₀ : ℕ, 0 < D ∧ M ∣ D ∧
      (∀ j : ℕ, let x := D*(t₀+j)
        BothShiftsAvoidThree (1+5*x^2) ∧ ∀ a, ¬ QuadraticFourWorksAt
          (fun i n => (F a).value i n + (r a i).eval (n:ℝ) / (q a i).eval (n:ℝ)) x) ∧
      ∀ L : ℕ, DensityOne (fun j => let x := D*(t₀+j)
        HasCompletions 5 (1+5*x^2) (x^2+2) L) := by
  apply density_one_many_outside_menu F _ _ M hM
  exact fun a i => ((r a i).div_tendsto_zero_of_degree_lt (q a i) (hdeg a i)).comp
    tendsto_natCast_atTop_atTop

#print axioms density_one_many_outside_menu
#print axioms density_one_many_outside_rational_menu

end ErdosStraus
