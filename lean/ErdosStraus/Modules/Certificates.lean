-- M02 Residue certificates and finite bounds

-- M02.1 Soundness of integer and polynomial certificates
import ErdosStraus.Certificate
import ErdosStraus.PolynomialCertificate

-- M02.2 Numerator five through the prime 997
import ErdosStraus.Five997

-- M02.3 Numerator six through the prime 4999
import ErdosStraus.Six4999

-- M02.4 The remaining prime obligation
import ErdosStraus.Checkpoint

-- M02.T Recover both targets from the surviving primes
-- check structure/verify-five-unit-fraction-power-paths.py
section
open ErdosStraus

-- A caller must supply the full residual prime obligation.
example (solve : ∀ p : ℕ, p.Prime → B5 ∣ p - 1 → Egyptian 5 p 4)
    (n : ℕ) (hn : 2 ≤ n) : Egyptian 5 n 4 ∧ Egyptian 6 n 5 := by
  obtain ⟨five, six⟩ := targets_iff_residual_five_primes.mpr solve
  exact ⟨five n hn, six n hn⟩
end

#print axioms ErdosStraus.Certificate.Row.sound
#print axioms ErdosStraus.Certificate.Poly.sound
#print axioms ErdosStraus.B5_eq_primorial
#print axioms ErdosStraus.B6_eq_primorial
#print axioms ErdosStraus.failure_five_B5
#print axioms ErdosStraus.failure_six_B6
#print axioms ErdosStraus.five_through_10_pow_422
#print axioms ErdosStraus.six_through_10_pow_2142
#print axioms ErdosStraus.targets_iff_residual_five_primes
#print axioms ErdosStraus.necessary_above_six
