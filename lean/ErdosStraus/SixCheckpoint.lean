import ErdosStraus.Five499
import ErdosStraus.SixCertificates
import ErdosStraus.SixPowers

namespace ErdosStraus

set_option maxRecDepth 30000
set_option maxHeartbeats 0

/-- Incoming six-over-n modulus for the independent fresh-prime certificates. -/
theorem failure_six_parent {n : ℕ} (hn : 2 ≤ n) (hf : ¬ Egyptian 6 n 5) :
    Certificate.Six.parent ∣ n-1 := by
  have hm := six_modulus_of_five (M := 18918900 * ((List.range 500).filter Nat.Prime).prod)
    (fun _ => failure_five_499) hn hf
  have h₀ : 18918900 * ((List.range 500).filter Nat.Prime).prod = 2361958924114836383961038264932994673302416739270164442929217944872171936945424193573521666018167149937703579935771700068153831698710762935188094706645375495100019851681998139714070311556338544422413480590133821000 := by decide +kernel
  rw [h₀] at hm
  exact Nat.lcm_dvd hm (failure_six_201600 hn hf)

end ErdosStraus
