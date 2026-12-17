import ErdosStraus.PrimePositionRuns

namespace ErdosStraus.PrimePositionTriangleDensity

open Filter PrimePositionCounts PrimePositionResidueDensity PrimeDensityDiagonal
open scoped Topology

/-- Every numerator/position pair in the bounded product range doubles
exactly and has a polylogarithmic number of decompositions of both types. -/
def TriangleRich (H : ℕ) (ε : ℝ) (p : ℕ) : Prop :=
  ∀ k j : ℕ, 2 ≤ k → 0 < j → 4 ≤ k*j → k*j ≤ H+1 →
    typeICount k p (p/k+j) = 2*typeIICount k p (p/k+j) ∧
      FourPrimeBothTypes.BothTypes k p (p/k+j) ((Real.log p)^ε)

/-- The doubling part is exact on every prime satisfying the congruences. -/
theorem triangle_exact {H p : ℕ} (hp : p.Prime)
    (cls : ∀ n : ℕ, 0 < n → n ≤ H+1 → p ≡ 1 [MOD n])
    {k j : ℕ} (hk : 2 ≤ k) (hj : 0 < j) (hk4 : 4 ≤ k*j) (hkH : k*j ≤ H+1) :
    typeICount k p (p/k+j) = 2*typeIICount k p (p/k+j) := by
  let h := k*j-1
  have hh : 3 ≤ h := by dsimp [h]; omega
  have hhH : h ≤ H := by dsimp [h]; omega
  have kb : k ≤ k*j := by simpa using Nat.mul_le_mul_left k hj
  have rp := Nat.mod_eq_of_modEq (cls k (by omega) (kb.trans hkH)) (show 1<k by omega)
  have edge : k*(p/k+j)=p+h := by
    have := Nat.mod_add_div p k
    rw [Nat.mul_add]
    dsimp [h]
    omega
  have hsmall : h<p := by
    by_contra! hn
    have key := cls p hp.pos (by omega)
    simp [Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt] at key
  have cH : (p:ZMod h)=1 := by simpa using
    (ZMod.natCast_eq_natCast_iff p 1 h).mpr (cls h (by omega) (by omega))
  have nd : ¬ h ∣ 2 := fun hd => by
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  simpa [nd] using exact_type_ratio_of_prime_residue_one hp hk (by omega) hsmall edge cH

/-- One multiplicity exponent works for every compatible reduced class,
including all further refinements. The density is among all primes. -/
theorem triangle_density_uniform (H : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Q a : ℕ, 0 < Q → a.Coprime Q →
      (∀ n : ℕ, 0 < n → n ≤ H+1 → n ∣ Q ∧ a ≡ 1 [MOD n]) →
      Tendsto (primeShare (fun p => p ≡ a [MOD Q] ∧ TriangleRich H ε p)) atTop
        (𝓝 (1/(Q.totient:ℝ))) := by
  obtain ⟨ε,hε,hbad⟩ := FourPrimeBothTypes.fixed_window_both_types_density_one (H+1) (H+1)
  let E (p : ℕ) := ∃ k j : ℕ, 2≤k ∧ k≤H+1 ∧ 0<j ∧ j≤H+1 ∧
    ¬FourPrimeBothTypes.BothTypes k p (p/k+j) ((Real.log p)^ε)
  have exc : Tendsto (primeShare E) atTop (𝓝 0) := hbad
  refine ⟨ε,hε,?_⟩
  intro Q a hQ cop hd
  have base := PrimePositionCRTProduct.unrestricted Q a hQ (Nat.coprime_one_right _) cop
  simp only [true_and] at base
  apply transfer base exc
  intro p hp good
  refine ⟨And.left,fun con => ⟨con,?_⟩⟩
  intro k j hk hj hk4 hkH
  have key (n : ℕ) (hn : 0<n) (nb : n≤H+1) : p ≡ 1 [MOD n] :=
    (Nat.ModEq.of_dvd (hd n hn nb).1 con).trans (hd n hn nb).2
  refine ⟨triangle_exact hp key hk hj hk4 hkH,?_⟩
  have kj : k ≤ k*j := by simpa using Nat.mul_le_mul_left k hj
  have jk : j ≤ k*j := by
    simpa using Nat.mul_le_mul_right j (show 1≤k by omega)
  by_contra hn
  exact good ⟨k,j,hk,kj.trans hkH,hj,jk.trans hkH,hn⟩

/-- Density on the identity class of any multiple of all required moduli. -/
theorem triangle_density {H Q : ℕ} (hQ : 0<Q)
    (hd : ∀ n : ℕ, 0<n → n≤H+1 → n∣Q) :
    ∃ ε : ℝ, 0<ε ∧ Tendsto (primeShare (fun p => p ≡ 1 [MOD Q] ∧ TriangleRich H ε p))
      atTop (𝓝 (1/(Q.totient:ℝ))) := by
  obtain ⟨ε,hε,all⟩ := triangle_density_uniform H
  exact ⟨ε,hε,all Q 1 hQ (Nat.coprime_one_left _)
    (fun n hn nb => ⟨hd n hn nb,Nat.ModEq.refl _⟩)⟩

#print axioms triangle_exact
#print axioms triangle_density_uniform
#print axioms triangle_density

end ErdosStraus.PrimePositionTriangleDensity
