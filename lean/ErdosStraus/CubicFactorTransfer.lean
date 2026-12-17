import ErdosStraus.QuantitativeCubic
import ErdosStraus.IntegralFactorization

namespace ErdosStraus.BinomialShift

/-- Linear and quadratic factors are already covered unconditionally.
The cubic estimate on the same progression extends those bounds to
every nontrivial factorization of total degree at most seven. -/
theorem reducible_degree_le_seven_of_cubic_logRich (Q R : Polynomial ℤ) (k A M : ℕ)
    (hk : 0<k) (hM : 0<M) (hQ : 0<Q.natDegree) (hR : 0<R.natDegree)
    (hdeg : (Q*R).natDegree≤7) (hp : 0<(Q*R).leadingCoeff) (H : ℝ) (hH : 0<H)
    (hcubic : ∀ P : Polynomial ℤ, P.natDegree=3 → 0<P.leadingCoeff →
      LogRich k (fun j => (P.eval ((A+M*j:ℕ):ℤ)).toNat) H) :
    LogRich k (fun j => ((Q*R).eval ((A+M*j:ℕ):ℤ)).toNat) H := by
  apply reducible_logRich_of_low_degree Q R 3 k A M H hM hQ hR hdeg hp
  intro P hc hd hl
  by_cases h : P.natDegree=3
  · exact hcubic P h hl
  exact low_degree_polynomial_logRich P k A M hk hM hc (by omega) hl H hH

#print axioms reducible_degree_le_seven_of_cubic_logRich

/-- Every integer polynomial with a nonconstant factorization, positive
leading coefficient and degree at most seven has all logarithmic savings. -/
theorem reducible_degree_le_seven_logRich (Q R : Polynomial ℤ) (k A M : ℕ)
    (hk : 0<k) (hM : 0<M) (hQ : 0<Q.natDegree) (hR : 0<R.natDegree)
    (hdeg : (Q*R).natDegree≤7) (hp : 0<(Q*R).leadingCoeff) (H : ℝ) (hH : 0<H) :
    LogRich k (fun j => ((Q*R).eval ((A+M*j:ℕ):ℤ)).toNat) H :=
  reducible_degree_le_seven_of_cubic_logRich Q R k A M hk hM hQ hR hdeg hp H hH
    (fun P hd hl => cubic_polynomial_logRich P k A M hk hM hd hl H hH)

#print axioms reducible_degree_le_seven_logRich

/-- In particular the result applies to every nonconstant positive-leading
integer polynomial of degree at most seven reducible over the rationals. -/
theorem rationally_reducible_degree_le_seven_logRich (P : Polynomial ℤ) (k A M : ℕ)
    (hk : 0<k) (hM : 0<M) (hpos : 0<P.natDegree) (hdeg : P.natDegree≤7)
    (hl : 0<P.leadingCoeff) (hred : ¬ Irreducible (P.map (Int.castRingHom ℚ))) (H : ℝ) (hH : 0<H) :
    LogRich k (fun j => (P.eval ((A+M*j:ℕ):ℤ)).toNat) H := by
  obtain ⟨Q,R,hQ,hR,rfl⟩ := exists_integral_factorization_of_rat_reducible P hpos hred
  exact reducible_degree_le_seven_logRich Q R k A M hk hM hQ hR hdeg hl H hH

#print axioms rationally_reducible_degree_le_seven_logRich

end ErdosStraus.BinomialShift
