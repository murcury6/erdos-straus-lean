import ErdosStraus.PrimePositionDoubleLaw
import ErdosStraus.PrimePositionQuinticSymmetry

namespace ErdosStraus.PrimePositionElevenValuation

private theorem cast_class {n a : ℕ} (hr : n % 11 = a) : (n : ZMod 11) = a := by
  rw [← hr]
  simp

private theorem cast_square {n : ℕ}
    (hr : n % 11 = 3 ∨ n % 11 = 4 ∨ n % 11 = 5 ∨ n % 11 = 9) :
    (n : ZMod 11) = 3 ∨ (n : ZMod 11) = 4 ∨
      (n : ZMod 11) = 5 ∨ (n : ZMod 11) = 9 := by
  rcases hr with h | h | h | h
  · exact Or.inl (cast_class h)
  · exact Or.inr (Or.inl (cast_class h))
  · exact Or.inr (Or.inr (Or.inl (cast_class h)))
  · exact Or.inr (Or.inr (Or.inr (cast_class h)))

/-- A positive exact valuation at an odd prime passes from p+11 to the
third candidate denominator on the gap-eleven branch. -/
theorem valuation_in_third {p q e : ℕ} (hp4 : p%4=1) (hq : q.Prime)
    (hc : q.Coprime 4) (he : 0<e) (hd : q^e∣p+11) (hn : ¬q^(e+1)∣p+11) :
    q∈(p/4+3).primeFactors ∧ (p/4+3).factorization q=e := by
  let x := p/4+3
  have hx : x ≠ 0 := by dsimp [x]; omega
  have hgap : 4*x = p+11 := by dsimp [x]; omega
  have hdx : q^e ∣ x :=
    (hc.pow_left e).dvd_of_dvd_mul_left (hgap ▸ hd)
  have hnx : ¬q^(e+1) ∣ x :=
    fun h => hn (hgap ▸ dvd_mul_of_dvd_right h 4)
  have lower := (hq.pow_dvd_iff_le_factorization hx).mp hdx
  have upper := mt (hq.pow_dvd_iff_le_factorization hx).mpr hnx
  have hv : x.factorization q = e := by omega
  have hfactor := Nat.mem_primeFactors.mpr ⟨hq,(dvd_pow_self q he.ne').trans hdx,hx⟩
  exact ⟨hfactor,hv⟩

/-- An exact prime exponent in p+11 that supplies an order-five period
forces doubling of strict representation counts at the third position. -/
theorem doubles_of_valuation {p q e : ℕ} (hp : p.Prime) (hp11 : 11 < p)
    (hp4 : p % 4 = 1) (hpr : p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9)
    (hq : q.Prime) (hc : q.Coprime 4)
    (hqr : q % 11 = 3 ∨ q % 11 = 4 ∨ q % 11 = 5 ∨ q % 11 = 9)
    (he : 0 < e) (hfive : 5 ∣ 2*e+1) (hd : q^e ∣ p+11) (hn : ¬ q^(e+1) ∣ p+11) :
    PrimePositionDoubleLaw.doubles 3 p := by
  obtain ⟨hfactor,hv⟩ := valuation_in_third hp4 hq hc he hd hn
  have hgap : 4*(p/4+3)=p+11 := by omega
  exact PrimePositionQuinticSymmetry.gap_eleven_type_ratio hp (by decide : 2 ≤ 4)
    hp11 hgap hfactor (hv ▸ hfive) (cast_square hqr) (Or.inr (cast_square hpr))

#print axioms valuation_in_third
#print axioms doubles_of_valuation

end ErdosStraus.PrimePositionElevenValuation
