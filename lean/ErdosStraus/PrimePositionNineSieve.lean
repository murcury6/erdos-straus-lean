import ErdosStraus.PrimePositionSimpleFactors

namespace ErdosStraus.PrimePositionNineSieve

open Filter Finset FourPrimeTypeIDensity PrimeDensityDiagonal PrimePositionSimpleFactors
open scoped Classical Topology

/-- A prime q>9 congruent to four modulo nine divides p+9 exactly once. -/
def hasFactor (p : ℕ) : Prop := hasSimple 9 9 4 9 p

theorem factor_at_third {p : ℕ} (hp4 : p%4=3) (h : hasFactor p) :
    ∃ q∈(p/4+3).primeFactors, (p/4+3).factorization q=1 ∧ q%9=4 := by
  obtain ⟨q,hq,hn⟩ := h
  obtain ⟨hq,hq9,qr⟩ := mem_filter.mp hq
  obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hq
  let x := p/4+3
  have hx : x≠0 := by dsimp [x]; omega
  have he : 4*x=p+9 := by dsimp [x]; omega
  rw [←he] at hd
  have hdx := (hprime.dvd_mul.mp hd).resolve_left
    (fun h => (Nat.le_of_dvd (by decide : 0<4) h).not_gt (by omega))
  have hnx : ¬q^2∣x := fun h => hn (he ▸ dvd_mul_of_dvd_right h 4)
  have first := (hprime.pow_dvd_iff_le_factorization hx (k:=1)).mp (by simpa using hdx)
  have second := mt (hprime.pow_dvd_iff_le_factorization hx (k:=2)).mpr hnx
  have val : x.factorization q=1 := le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge second)) first
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨hprime,hdx,hx⟩,val,qr⟩

/-- Quantitative upper bound for primes missing a simple factor in this class. -/
theorem few_missing (δ : ℝ) (hδ : 0<δ) (ht : δ<1/192) :
    ∀ᶠ X : ℕ in atTop, (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ ¬hasFactor p}:ℝ)
      ≤ 7*X*(Real.log X)^(-(1+δ)) :=
  few_without_simple 9 9 4 9 (by decide) le_rfl (by decide) (by decide) (by decide)
    δ hδ (by rw [show Nat.totient 9=6 by decide]; norm_num at *; exact ht)

theorem missing_density_zero : Tendsto (primeShare (fun p => ¬hasFactor p)) atTop (𝓝 0) :=
  zero_of_few (δ:=1/384) (by norm_num) (few_missing _ (by norm_num) (by norm_num))

#print axioms factor_at_third
#print axioms few_missing
#print axioms missing_density_zero

end ErdosStraus.PrimePositionNineSieve
