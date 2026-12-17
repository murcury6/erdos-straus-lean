import ErdosStraus.PrimePositionScaleCounts
import ErdosStraus.ScaleAmplification
import ErdosStraus.PrimePositionCompositeRun
import ErdosStraus.ScaledPrimeRunWitness

namespace ErdosStraus.PrimeRunScaleContrast

open Finset PrimePositionCounts PrimePositionScaleCounts ScaleAmplification

/-- One common progression of scales changes the divisibility bias by an
arbitrarily prescribed factor throughout the whole window of a fixed input. -/
theorem scale_window (p H B : ℕ) (big : 2*(H+1)<p) :
    ∃ F : ℕ, 0<F ∧ ∀ s : ℕ, 0<s → F∣s → ∀ k j : ℕ, 2≤k → 0<j →
      4≤k*j → k*j≤H+1 →
      let x := p/k+j
      typeIICount k (s*p) (s*x) = typeIICount k p x ∧
        B*typeIICount k (s*p) (s*x) ≤ typeICount k (s*p) (s*x) := by
  let pairs := (range (H+2)) ×ˢ (range (H+2))
  let weight (ij : ℕ × ℕ) := B*typeIICount ij.1 p (p/ij.1+ij.2)
  let L := pairs.sup weight
  refine ⟨amplifier H L p,Nat.factorial_pos _,?_⟩
  intro s hs hF k j hk hj _ hmax
  have kb : k≤k*j := by simpa using Nat.mul_le_mul_left k (show 1≤j by omega)
  have jb : j≤k*j := by simpa using Nat.mul_le_mul_right j (show 1≤k by omega)
  have inPairs : (k,j)∈pairs := mem_product.mpr
      ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have enough : B*typeIICount k p (p/k+j) ≤ L := le_sup (f:=weight) inPairs
  let h := k*j-p%k
  have rem := Nat.mod_lt p (by omega : 0<k)
  have hh : 0<h := by dsimp [h]; omega
  have hhH : h≤H+1 := (Nat.sub_le _ _).trans hmax
  have edge : k*(p/k+j) = p+h := by
    have := Nat.mod_add_div p k
    rw [mul_add]
    dsimp [h]
    omega
  obtain ⟨hx,xlt⟩ := ScaledPrimeRunWitness.position_bounds hk hj hmax big
  have both := typeII_scale (k:=k) (p:=p) (x:=p/k+j) hs
  refine ⟨both,?_⟩
  rw [both]
  exact enough.trans (typeI_amplifies (by omega) hx xlt.le hh (by omega) hhH edge hs hF)

/-- Every prime in a reduced class starts with positive exact doubling at
all positions. For every prescribed factor B, a common progression of its
multiples keeps the two-divisible counts fixed and attains that factor. -/
theorem prime_runs_and_multiples (M H B : ℕ) (hM : 0<M) :
    ∃ D a : ℕ, 0<D ∧ a.Coprime D ∧ ∀ p : ℕ, p.Prime → p ≡ a [MOD D] →
      p ≡ 1 [MOD M] ∧ ∃ F : ℕ, 0<F ∧ ∀ s : ℕ, 0<s → F∣s →
        ∀ k j : ℕ, 2≤k → 0<j → 4≤k*j → k*j≤H+1 →
          let x := p/k+j
          0<typeIICount k p x ∧ typeICount k p x = 2*typeIICount k p x ∧
            typeIICount k (s*p) (s*x) = typeIICount k p x ∧
            B*typeIICount k (s*p) (s*x) ≤ typeICount k (s*p) (s*x) := by
  let N := (2*(H+1)).factorial
  let D := PrimePositionCompositeRun.modulus H 1 (M*N)
  obtain ⟨hD,a,ha,marks⟩ := PrimePositionCompositeRun.explicit_modulus_run H 1 (M*N)
    (Nat.mul_pos hM (Nat.factorial_pos _))
  refine ⟨D,a,hD,ha,?_⟩
  intro p hp cls
  obtain ⟨res,run⟩ := marks p hp cls
  have big : 2*(H+1)<p := by
    by_contra! small
    have pd := Nat.dvd_factorial hp.pos small
    have eq := Nat.ModEq.of_dvd (pd.trans (dvd_mul_left N M)) res
    have := hp.one_lt
    simp [Nat.ModEq,Nat.mod_eq_of_lt this] at eq
  obtain ⟨F,hF,scale⟩ := scale_window p H B big
  refine ⟨Nat.ModEq.of_dvd (dvd_mul_right M N) res,F,hF,?_⟩
  intro s hs hd k j hk hj hlo hhi
  obtain ⟨ratio,count⟩ := run k j hk hj hlo hhi
  norm_num at count
  exact ⟨by omega,ratio,scale s hs hd k j hk hj hlo hhi⟩

#print axioms scale_window
#print axioms prime_runs_and_multiples

end ErdosStraus.PrimeRunScaleContrast
