import ErdosStraus.ScaleAmplificationDensity

namespace ErdosStraus.ScaleThirteen

open PrimePositionCounts PrimePositionScaleCounts QuadraticDensity

/-- The first denominator 4 at 4/13 has two largest-only completions
and one completion with both trailing denominators divisible by 13. -/
theorem base_counts : typeICount 4 13 4 = 2 ∧ typeIICount 4 13 4 = 1 := by
  have one := typeI_exact (k:=4) (x:=4) (h:=3) (by decide : Nat.Prime 13)
    (by decide) (by decide) (by decide) (by decide)
  have both := typeII_exact (k:=4) (x:=4) (h:=3) (by decide : Nat.Prime 13)
    (by decide) (by decide) (by decide) (by decide)
  have h₁ : (twistedDivisors 3 13 4).card=2 := by decide
  have h₂ : (binaryCompletionDivisors 3 4).card=2 := by decide
  rw [h₂,if_neg (by decide)] at both
  exact ⟨one.trans h₁,by omega⟩

/-- At the first denominator 4s the unique both-divisible completion survives
at every positive scale, with trailing denominators 26s and 52s. -/
theorem both_at_every_scale {s : ℕ} (hs : 0<s) :
    typeIICount 4 (13*s) (4*s)=1 := by
  simpa only [mul_comm 13 s,mul_comm 4 s] using
    (typeII_scale (k:=4) (p:=13) (x:=4) hs).trans base_counts.2

/-- In each fixed scale progression almost every scale gives at least 2+L
largest-only completions, while the both-divisible count remains one. -/
theorem many_one_in_progression (L A M : ℕ) (hM : 0<M) :
    DensityOne (fun j =>
      let s := A+M*j
      2+L ≤ typeICount 4 (13*s) (4*s) ∧ typeIICount 4 (13*s) (4*s)=1) := by
  have all := ScaleAmplification.density_one_amplification 13 2 L A M (by decide) hM
  intro ε hε
  apply (all ε hε).mono
  intro j hj
  have h := hj 4 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa only [base_counts.1,base_counts.2,mul_comm 13 (A+M*j),mul_comm 4 (A+M*j)] using h

#print axioms base_counts
#print axioms both_at_every_scale
#print axioms many_one_in_progression

end ErdosStraus.ScaleThirteen
