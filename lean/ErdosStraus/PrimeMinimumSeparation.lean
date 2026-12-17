import ErdosStraus.PrimeMinimumQuartet

namespace ErdosStraus.PrimeMinimumQuartet

/-- On this quadratic family both first-shift factor tests fail. A divisor
of the first cofactor nonetheless gives a strict quartet at the minimum. -/
theorem quadratic_minimum_quartet {x : ℕ} (large : 1009<1+5*x^2)
    (hd : 1009∣x^2+1) : MinimumQuartet (1+5*x^2) ∧ BothShiftsAvoidThree (1+5*x^2) := by
  refine ⟨?_, both_shifts_avoid_three_on_quadratic x⟩
  obtain ⟨A,hA⟩ := hd
  apply quartet_of_nested_divisors (d:=1009) (r:=11) (A:=A) (B:=23) (V:=4)
  · calc 1+5*x^2+4 = 5*(x^2+1) := by ring
         _ = 5*(A*1009) := by rw [hA,mul_comm 1009 A]
  · decide
  · decide
  · decide
  · exact large
  · decide

/-- At prime inputs the same permissive first denominator admits exactly
three further terms in this construction, and no two-term completion. -/
theorem quadratic_prime_separation {x : ℕ} (even : 2∣x) (hp : (1+5*x^2).Prime)
    (large : 1009<1+5*x^2) (hd : 1009∣x^2+1) :
    let p := 1+5*x^2
    MinimumQuartet p ∧ BothShiftsAvoidThree p ∧
      ¬∃ ds : List ℕ, ds.length=2 ∧ (∀ d∈ds, 0<d) ∧
        (5:ℚ)/p=unitSum ((p/5+1)::ds) := by
  dsimp only
  obtain ⟨quart,avoid⟩ := quadratic_minimum_quartet large hd
  refine ⟨quart,avoid,?_⟩
  have mod20 : (1+5*x^2)%20=1 := by
    obtain ⟨z,rfl⟩ := even
    rw [show 1+5*(2*z)^2=20*z^2+1 by ring]
    omega
  intro h
  have first : 5*((1+5*x^2)/5+1)=1+5*x^2+4 := by omega
  obtain ⟨q,pq,hq,rem⟩ := (three_with_first_shift_iff hp mod20 first).mp h
  apply avoid ⟨q,pq,rem,Or.inr ?_⟩
  simpa only [show (1+5*x^2+4)/5=(1+5*x^2)/5+1 by omega] using hq

#print axioms quadratic_minimum_quartet
#print axioms quadratic_prime_separation

end ErdosStraus.PrimeMinimumQuartet
