import ErdosStraus.LucasCertificate
import ErdosStraus.Primorial500
import ErdosStraus.ShiftFive

namespace ErdosStraus.ShiftExamples

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

private def small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499]

private theorem small_prime : ∀ q∈small, Nat.Prime q := by norm_num [small]

/-- The intermediate modulus used in these two historical examples. -/
def M : ℕ := 132300*small.prod

theorem M_spec : M=132300*((List.range 500).filter Nat.Prime).prod := by
  rw [primorial_500]; rfl

/-- The multipliers are relative to the intermediate modulus M. -/
def first : ℕ := 1+64646*M
def second : ℕ := 1+5305895*M
def cofactor : ℕ := (second+5)/6

theorem first_prime : first.Prime := by
  let extra : List ℕ := [2,2,2,3,3,3,5,5,7,7,32323]
  apply LucasCertificate.sound (a:=523) (fuel:=730) (small++extra)
    (by decide) (by decide) (by decide)
  · have h : ∀ q∈extra, Nat.Prime q := by norm_num [extra]
    intro q hq
    exact (List.mem_append.mp hq).elim (small_prime q) (h q)
  · decide +kernel
  · decide +kernel

theorem second_prime : second.Prime := by
  let extra : List ℕ := [2,2,3,3,3,5,5,5,7,7,7,151597]
  apply LucasCertificate.sound (a:=757) (fuel:=730) (small++extra)
    (by decide) (by decide) (by decide)
  · have h : ∀ q∈extra, Nat.Prime q := by norm_num [extra]
    intro q hq
    exact (List.mem_append.mp hq).elim (small_prime q) (h q)
  · decide +kernel
  · decide +kernel

theorem cofactor_prime : cofactor.Prime := by
  let extra : List ℕ := [2,3,3,5,5,5,7,7,7,151597]
  apply LucasCertificate.sound (a:=2) (fuel:=730) (small++extra)
    (by decide) (by decide) (by decide)
  · have h : ∀ q∈extra, Nat.Prime q := by norm_num [extra]
    intro q hq
    exact (List.mem_append.mp hq).elim (small_prime q) (h q)
  · decide +kernel
  · decide +kernel

theorem first_targets : Egyptian 5 first 4 ∧ Egyptian 6 first 5 :=
  shifted_five_of_divisor_class (v:=631) (by decide) (by decide) (by decide) (by decide)

theorem second_targets : Egyptian 5 second 3 ∧ Egyptian 5 second 4 ∧ Egyptian 6 second 5 :=
  shifted_nine_ternary (s:=719) (k:=80) (by decide) (by decide) (by decide)

theorem example_sizes : 10^216≤first ∧ first<10^217 ∧ 10^217≤second ∧ second<10^218 := by decide

#print axioms first_prime
#print axioms second_prime
#print axioms cofactor_prime
#print axioms first_targets
#print axioms second_targets

end ErdosStraus.ShiftExamples


