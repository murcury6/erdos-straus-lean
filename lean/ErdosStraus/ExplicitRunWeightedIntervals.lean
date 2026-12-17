import ErdosStraus.ExplicitRunInputs

namespace ErdosStraus.ExplicitRunTransfer

open Filter Finset Real

private noncomputable def intervalWeight (X Y : ℕ) (P : ℕ → Prop) : ℝ := by
  classical
  exact ∑ p ∈ (Ioc (X-Y) X).filter (fun p => p.Prime ∧ P p), log p

/-- The Chebyshev prime sum on one class in the interval (X-Y,X]. -/
noncomputable def intervalTheta (X Y D a : ℕ) : ℝ :=
  intervalWeight X Y (fun p => p ≡ a [MOD D])

/-- A weighted corollary of Thorner and Zaman, *Refinements to the prime
number theorem for arithmetic progressions*, Theorem 1.1 and (1.2), (1.7),
(1.8), https://arxiv.org/abs/2108.10878. This proposition is the external
analytic input. The exceptional-zero factor costs at most a square root
of D, and the totient costs at most D. The modulus exponent can be chosen
small enough to bound the relative error by one half. -/
def WeightedPrimeIntervals : Prop :=
  ∀ α : ℝ, 32/37 < α → α < 1 → ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧
    ∀ᶠ X : ℕ in atTop, ∀ Y D a : ℕ, (X:ℝ)^α ≤ Y → Y ≤ X → 2 ≤ D →
      a.Coprime D → log D ≤ κ * log X →
      c * Y / (D:ℝ)^(3/2:ℝ) ≤ intervalTheta X Y D a

private theorem intervalWeight_le_count (X Y : ℕ) (P : ℕ → Prop) :
    intervalWeight X Y P ≤ (primeCount X Y P:ℝ) * log X := by
  classical
  let S := (Ioc (X-Y) X).filter (fun p => p.Prime ∧ P p)
  change ∑ p ∈ S, log p ≤ (S.card:ℝ) * log X
  calc
    ∑ p ∈ S, log p ≤ ∑ _p ∈ S, log X := by
      apply sum_le_sum
      intro p hp
      obtain ⟨inside,pr,_⟩ := mem_filter.mp hp
      exact log_le_log (by exact_mod_cast pr.pos) (by exact_mod_cast (mem_Ioc.mp inside).2)
    _ = _ := by simp

/-- Removing the prime weights costs at most a factor of log X. -/
theorem intervalTheta_le_count (X Y D a : ℕ) :
    intervalTheta X Y D a ≤ (primeCount X Y (fun p => p ≡ a [MOD D]):ℝ) * log X :=
  intervalWeight_le_count X Y _

private theorem count_le {X Y : ℕ} {P Q : ℕ → Prop} (h : ∀ p, P p → Q p) :
    primeCount X Y P ≤ primeCount X Y Q := by
  classical
  apply card_le_card
  intro p hp
  obtain ⟨hi,pr,hp⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hi,pr,h p hp⟩

private theorem absorb_weights {x d y c ε η : ℝ}
    (hx : 1<x) (hd : 0<d) (hy : 0≤y) (hc : 0<c)
    (hη : η≤ε/3) (budget : log d≤η*log x)
    (small : log x≤c*x^(ε/2)) :
    y*x^(-ε)*log x ≤ c*y/d^(3/2:ℝ) := by
  have xp := lt_trans zero_lt_one hx
  have L := log_pos hx
  have dp := rpow_pos_of_pos hd (3/2:ℝ)
  have db : d^(3/2:ℝ) ≤ x^(ε/2) := by
    apply (log_le_log_iff dp (rpow_pos_of_pos xp _)).mp
    rw [log_rpow hd,log_rpow xp]
    have z := budget.trans (mul_le_mul_of_nonneg_right hη L.le)
    linarith
  apply (le_div_iff₀ dp).mpr
  calc
    y*x^(-ε)*log x*d^(3/2:ℝ) ≤ y*x^(-ε)*(c*x^(ε/2))*x^(ε/2) := by gcongr
    _ = c*y*(x^(-ε)*(x^(ε/2)*x^(ε/2))) := by ring
    _ = c*y := by
      rw [←rpow_add xp,←rpow_add xp]
      ring_nf
      simp

/-- The weighted lower estimate implies the unweighted input at every
positive loss. Modulus one follows by retaining the odd primes. -/
theorem uniformPrimeIntervals_of_weighted (weighted : WeightedPrimeIntervals) :
    UniformPrimeIntervals := by
  classical
  intro α ε hα hα₁ hε
  obtain ⟨κ,c,hκ,hc,weighted⟩ := weighted α hα hα₁
  let η := min κ (ε/3)
  have ηpos : 0 < η := lt_min hκ (by positivity)
  have logs : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small := (isLittleO_log_rpow_atTop (half_pos hε)).bound hc
  refine ⟨η,ηpos,?_⟩
  filter_upwards [weighted,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually small,
    logs.eventually_ge_atTop (log 2 / η),eventually_gt_atTop (1:ℕ)]
    with X bounds weights two hx
  have Xgt : 1<(X:ℝ) := by exact_mod_cast hx
  have Xpos := lt_trans zero_lt_one Xgt
  have L := log_pos Xgt
  have absorb : log X ≤ c*(X:ℝ)^(ε/2) := by
    simpa [Real.norm_eq_abs,abs_of_nonneg L.le,
      abs_of_nonneg (rpow_pos_of_pos Xpos (ε/2)).le] using weights
  intro Y D a hY hYX hD cop budget
  have count {d r : ℕ} (dd : 2≤d) (rr : r.Coprime d) (db : log d ≤ η*log X) :
      (Y:ℝ)*(X:ℝ)^(-ε) ≤ (primeCount X Y (fun p => p ≡ r [MOD d]):ℝ) := by
    have lower := bounds Y d r hY hYX dd rr
      (db.trans (mul_le_mul_of_nonneg_right (min_le_left ..) L.le))
    apply le_of_mul_le_mul_right _ L
    exact (absorb_weights Xgt (by exact_mod_cast (show 0<d by omega)) (by positivity)
      hc (min_le_right ..) db absorb).trans (lower.trans (intervalTheta_le_count ..))
  by_cases dd : 2≤D
  · exact count dd cop budget
  · obtain rfl : D=1 := by omega
    have two' : log (2:ℕ) ≤ η*log X := by
      rw [mul_comm]
      exact (div_le_iff₀ ηpos).mp two
    refine (count (d:=2) (r:=1) (by decide) (by decide) two').trans (Nat.cast_le.mpr ?_)
    exact count_le (fun _ _ => Nat.modEq_one)

#print axioms intervalTheta_le_count
#print axioms uniformPrimeIntervals_of_weighted

end ErdosStraus.ExplicitRunTransfer
