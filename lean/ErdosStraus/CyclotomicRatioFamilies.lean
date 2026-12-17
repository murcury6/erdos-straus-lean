import ErdosStraus.EvenQuarticDensity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

namespace ErdosStraus.BinomialShift

open Polynomial

theorem cyclotomic_three_power_eval (v : ℕ) (x : ℤ) :
    (cyclotomic (3^(v+1)) ℤ).eval x = (x^(3^v))^2+x^(3^v)+1 := by
  rw [cyclotomic_prime_pow_eq_geom_sum (by decide : Nat.Prime 3)]
  simp [Finset.sum_range_succ]
  ring

/-- An explicit irreducible family of unbounded even degrees. At multiples
of any M its values are one modulo M. Typical members have many squarefree
ratio completions at a bounded distance from the smallest first denominator. -/
theorem cyclotomic_three_powers_logRatioRich (v k M : ℕ) (H : ℝ)
    (hk : 0<k) (hM : 0<M) (hH : 0<H) :
    let P := cyclotomic (3^(v+1)) ℤ
    Irreducible P ∧ (∀ j : ℕ, (M:ℤ)∣P.eval ((M*j:ℕ):ℤ)-1) ∧
      LogRatioRich k (fun j : ℕ => (P.eval ((M*j:ℕ):ℤ)).toNat) H := by
  intro P
  refine ⟨cyclotomic.irreducible (by positivity),?_,?_⟩
  · intro j
    let x : ℤ := (M*j:ℕ)
    have hv : 0<(3:ℕ)^v := by positivity
    have hx : (M:ℤ) ∣ x := by dsimp [x]; exact_mod_cast (dvd_mul_right M j)
    have hy := hx.trans (dvd_pow_self x hv.ne')
    rw [show P=cyclotomic (3^(v+1)) ℤ from rfl,cyclotomic_three_power_eval,add_sub_cancel_right]
    exact dvd_add (hy.trans (dvd_pow_self _ (by decide : 2≠0))) hy
  · simpa [P,cyclotomic_three_power_eval] using quadratic_power_logRatioRich 1 (3^v) k 0 M 1 1 H
      (by decide) (by positivity) hk hM hH (by decide) (by decide) (by decide)

#print axioms cyclotomic_three_powers_logRatioRich

end ErdosStraus.BinomialShift
