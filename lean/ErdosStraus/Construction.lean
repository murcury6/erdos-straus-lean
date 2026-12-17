import ErdosStraus.Basic

namespace ErdosStraus

theorem egyptian_three {k n x y z : ℕ} (hn : 0 < n) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z)
    (eqn : k*x*y*z = n*(y*z+x*z+x*y)) : Egyptian k n 3 := by
  refine ⟨[x,y,z], rfl, ?_, ?_⟩
  · simpa using And.intro hx (And.intro hy hz)
  · have H : (k : ℚ)*x*y*z = (n : ℚ)*(y*z + (x : ℚ)*z + (x : ℚ)*y) := by
      exact_mod_cast eqn
    have hn' : (n : ℚ) ≠ 0 := by positivity
    have hx' : (x : ℚ) ≠ 0 := by positivity
    have hy' : (y : ℚ) ≠ 0 := by positivity
    have hz' : (z : ℚ) ≠ 0 := by positivity
    simp only [unitSum_cons, unitSum_nil, add_zero]
    field_simp
    linarith only [H]

/-- The three denominators work for every positive solution of the parameter equations. -/
theorem construction_identity {p V r D a : ℕ} (hp : 0 < p) (hV : 0 < V)
    (hr : 0 < r) (hD : 0 < D) (ha : 0 < a)
    (h₁ : 5*V = 4*p+1) (h₂ : V = r*D) (h₃ : 4*a = r+1) :
    (5 : ℚ)/p = 1/(p*(V : ℚ)) + 1/(a*(D : ℚ)) + 1/(a*r*(D : ℚ)) := by
  have e₁ : 5*(V : ℚ) = 4*p+1 := by exact_mod_cast h₁
  have e₂ : (V : ℚ) = r*(D : ℚ) := by exact_mod_cast h₂
  have e₃ : 4*(a : ℚ) = r+1 := by exact_mod_cast h₃
  have hpr : (p : ℚ) ≠ 0 := by positivity
  have hVr : (V : ℚ) ≠ 0 := by positivity
  have hrr : (r : ℚ) ≠ 0 := by positivity
  have hDr : (D : ℚ) ≠ 0 := by positivity
  have har : (a : ℚ) ≠ 0 := by positivity
  calc
    (5 : ℚ)/p = (4*p+1)/(p*(V : ℚ)) := by rw [← e₁]; field_simp
    _ = 1/(p*(V : ℚ)) + 4/V := by field_simp; ring
    _ = 1/(p*(V : ℚ)) + 1/(a*(D : ℚ)) + 1/(a*r*(D : ℚ)) := by
      rw [add_assoc]
      congr 1
      rw [e₂]
      field_simp
      linarith only [e₃]

theorem construction_three {p V r D a : ℕ} (hp : 0 < p) (hV : 0 < V)
    (hr : 0 < r) (hD : 0 < D) (ha : 0 < a)
    (h₁ : 5*V = 4*p+1) (h₂ : V = r*D) (h₃ : 4*a = r+1) :
    Egyptian 5 p 3 := by
  refine ⟨[p*V,a*D,a*r*D], rfl, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by positivity, by positivity, by positivity⟩
  · simpa [Nat.cast_mul, add_assoc] using construction_identity hp hV hr hD ha h₁ h₂ h₃

theorem construction_targets {p V r D a : ℕ} (hp : 0 < p) (hV : 0 < V)
    (hr : 0 < r) (hD : 0 < D) (ha : 0 < a)
    (h₁ : 5*V = 4*p+1) (h₂ : V = r*D) (h₃ : 4*a = r+1) :
    Egyptian 5 p 4 ∧ Egyptian 6 p 5 := by
  have H := egyptian_split (by decide : 0 < 3)
    (construction_three hp hV hr hD ha h₁ h₂ h₃)
  exact ⟨H, five_to_six hp H⟩

theorem example_538561 : Egyptian 5 538561 4 ∧ Egyptian 6 538561 5 :=
  construction_targets (V := 47*(89*103)) (r := 47) (D := 89*103) (a := 12)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl (by decide)

end ErdosStraus
