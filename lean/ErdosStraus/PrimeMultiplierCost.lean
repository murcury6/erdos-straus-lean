import ErdosStraus.PrimeMultiplierTriangle
import ErdosStraus.PrimePositionCRTProduct
import ErdosStraus.PrimePositionQuantitativeCRT

namespace ErdosStraus.PrimeMultiplierFrontier

open Filter PrimePositionWindowModulus PrimeDensityDiagonal
open scoped Topology

/-- The logarithm of the deterministic progression modulus is asymptotic
to the edge parameter. The extra constant 2 matches the least-prime bound. -/
theorem log_triangle_modulus (M : ℕ) (hM : 0<M) :
    Tendsto (fun q : ℕ => Real.log (2*triangleModulus M q : ℕ) / q) atTop (𝓝 1) := by
  have little : Tendsto (fun q : ℕ => Real.log q / q) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop (r:=1) zero_lt_one).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop)
  have const : Tendsto (fun q : ℕ => Real.log (2*(M:ℝ))/q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply (show Tendsto (fun q : ℕ => Real.log (2*(M:ℝ))/q +
      Real.log (modulus q)/q + Real.log q/q) atTop (𝓝 1) by
    simpa using (const.add log_modulus_asymptotic).add little).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
  simp only [triangleModulus,Nat.cast_mul,Nat.cast_ofNat]
  rw [show 2*((M:ℝ)*modulus q*q) = (2*(M:ℝ))*modulus q*q by ring]
  have m0 : (modulus q : ℝ) ≠ 0 := by exact_mod_cast (modulus_pos q).ne'
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have q0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Real.log_mul (x := (2*(M:ℝ))*modulus q) (y := q) (by positivity) q0,
    Real.log_mul (x := 2*(M:ℝ)) (y := modulus q) (by positivity) m0]
  ring

/-- For a fixed admissible edge the successful reduced class has positive
prime density. Every prime in the class satisfies all lower obstructions
and every applicable edge equality. -/
theorem triangle_prime_density {M q : ℕ} (hM : 0<M) (hq : q.Prime) (hMq : M<q) :
    ∃ a : ℕ, Tendsto (primeShare (fun p => p ≡ a [MOD triangleModulus M q] ∧
      q<p ∧ p ≡ 1 [MOD M] ∧ ∀ k j : ℕ, 4≤k → 0<j → k*j≤q+1 →
        (AtMultiplier k p j ↔ k*j=q+1))) atTop
          (𝓝 (1/((triangleModulus M q).totient:ℝ))) := by
  obtain ⟨a,hD,ha,run⟩ := triangle_progression hM hq hMq
  refine ⟨a,?_⟩
  have d := PrimePositionCRTProduct.unrestricted _ a hD (Nat.coprime_one_right _) ha
  simp only [true_and] at d
  apply d.congr
  intro X
  unfold primeShare
  congr 1
  congr 1
  apply congrArg Set.ncard
  ext p
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2,run p h.2.1 h.2.2⟩,fun h => ⟨h.1,h.2.1,h.2.2.1⟩⟩

/-- From any polynomial least-prime bound, obtain an actual prime of
size at most exp((A+δ)q) on every sufficiently large prime frontier q.
In particular all the realized least multiplier products are ≥ log p/(A+δ). -/
theorem logarithmic_prime_frontier {A M : ℕ}
    (least : PrimePositionQuantitativeCRT.PolynomialLeastPrime A) (hM : 0<M)
    {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ q : ℕ in atTop, q.Prime → ∃ p : ℕ, p.Prime ∧ q<p ∧
      Real.log p ≤ ((A:ℝ)+δ)*q ∧ p ≡ 1 [MOD M] ∧
      ∀ k j : ℕ, 4≤k → 0<j → k*j≤q+1 → (AtMultiplier k p j ↔ k*j=q+1) := by
  have lim := (log_triangle_modulus M hM).const_mul (A:ℝ)
  have bound := lim.eventually_lt_const (show (A:ℝ)*1 < (A:ℝ)+δ by linarith)
  filter_upwards [bound,eventually_gt_atTop M] with q cost big
  intro hq
  obtain ⟨a,hD,ha,run⟩ := triangle_progression hM hq big
  obtain ⟨p,hp,pc,small⟩ := least (triangleModulus M q) a hD ha
  obtain ⟨qp,base,tri⟩ := run p hp pc
  refine ⟨p,hp,qp,?_,base,tri⟩
  have hlog := Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ)<p)
    (by exact_mod_cast small : (p:ℝ) ≤ ((2*triangleModulus M q:ℕ):ℝ)^A)
  rw [Real.log_pow] at hlog
  apply hlog.trans
  have c : (A:ℝ) * (Real.log (2*triangleModulus M q:ℕ)/q) < (A:ℝ)+δ := cost
  rw [←mul_div_assoc] at c
  exact ((div_lt_iff₀ (by exact_mod_cast hq.pos : (0:ℝ)<q)).mp c).le

#print axioms log_triangle_modulus
#print axioms triangle_prime_density
#print axioms logarithmic_prime_frontier

end ErdosStraus.PrimeMultiplierFrontier
