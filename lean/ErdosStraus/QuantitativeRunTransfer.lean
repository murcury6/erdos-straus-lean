import ErdosStraus.ExplicitRunInputs

namespace ErdosStraus.ExplicitRunTransfer

open Filter Finset PrimePositionCounts

/-- Each position in the window has exact doubling and at least T type II completions. -/
def RunAt (M p : ℕ) (W T : ℝ) : Prop :=
  p ≡ 1 [MOD M] ∧ ∀ k j : ℕ, 2 ≤ k → 0 < j → 4 ≤ k*j → ((k*j:ℕ):ℝ) ≤ W →
    typeICount k p (p/k+j) = 2*typeIICount k p (p/k+j) ∧ T ≤ (typeIICount k p (p/k+j):ℝ)

private theorem primeCount_mono {X Y : ℕ} {P Q : ℕ → Prop}
    (h : ∀ p, p.Prime → P p → Q p) : primeCount X Y P ≤ primeCount X Y Q := by
  classical
  apply card_le_card
  intro p hp
  obtain ⟨hi,hp,hP⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hi,hp,h p hp hP⟩

private theorem log_seq : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- A continuum of width/multiplicity tradeoffs, uniform in the integer
parameters at each scale. The modulus budget only charges their product. -/
theorem interval_product_budget (crt : ControlledProgressions) (ap : UniformPrimeIntervals)
    {M : ℕ} (hM : 0 < M) {α ε : ℝ} (hα : 32/37 < α) (hα₁ : α < 1) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in atTop, ∀ Y H m : ℕ,
      (X:ℝ)^α ≤ Y → Y ≤ X → 4 ≤ H → 0 < m →
      (H:ℝ)*m ≤ b * Real.log X / Real.log (Real.log X) →
      ∀ W T : ℝ, W ≤ (H:ℝ)+1 →
        (∀ n : ℕ, (3:ℤ)^m - (-1)^m ≤ 4*(n:ℤ) → T ≤ (n:ℝ)) →
        (Y:ℝ)*(X:ℝ)^(-ε) ≤ (primeCount X Y (fun p => RunAt M p W T):ℝ) := by
  obtain ⟨C,hC,classes⟩ := crt M hM
  obtain ⟨η,hη,hprimes⟩ := ap α ε hα hα₁ hε
  let b := min (1/2:ℝ) (η/C)
  have hb : 0 < b := lt_min (by norm_num) (div_pos hη hC)
  have hb₁ : b ≤ 1/2 := min_le_left .. 
  have hCb : C*b ≤ η := by
    rw [mul_comm,← le_div_iff₀ hC]
    exact min_le_right ..
  refine ⟨b,hb,?_⟩
  filter_upwards [hprimes, log_seq.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp log_seq).eventually_ge_atTop 1] with X primes hL hl
  change 1 ≤ Real.log (Real.log X) at hl
  intro Y H m hlow hhigh hH hm hcost W T hW hT
  obtain ⟨D,a,hD,ha,hlog,good⟩ := classes H m hH hm
  have hl' : 0 < Real.log (Real.log X) := by linarith
  have hh : 0 < (H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have cost := (le_div_iff₀ hl').mp hcost
  have hx : 2*(H:ℝ)*m ≤ Real.log X := by
    have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ (H:ℝ)*m by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hb₁ (show 0 ≤ Real.log X by linarith)
    nlinarith only [h₁,h₂,cost]
  have hbudget : Real.log D ≤ η*Real.log X := calc
    _ ≤ _ := hlog
    _ ≤ C*(H:ℝ)*m*Real.log (Real.log X) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hx) (by positivity)
    _ = C*((H:ℝ)*m*Real.log (Real.log X)) := by ring
    _ ≤ C*(b*Real.log X) := mul_le_mul_of_nonneg_left cost hC.le
    _ = (C*b)*Real.log X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCb (by linarith)
  refine (primes Y D a hlow hhigh hD ha hbudget).trans (Nat.cast_le.mpr (primeCount_mono ?_))
  intro p hp hpa
  obtain ⟨hmod,localRun⟩ := good p hp hpa
  refine ⟨hmod,?_⟩
  intro k j hk hj hlo hhi
  have hkj : k*j ≤ H+1 := by exact_mod_cast hhi.trans hW
  obtain ⟨heq,hcnt⟩ := localRun k j hk hj hlo hkj
  exact ⟨heq,hT _ hcnt⟩

#print axioms interval_product_budget

end ErdosStraus.ExplicitRunTransfer
