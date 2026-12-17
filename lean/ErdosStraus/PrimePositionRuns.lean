import ErdosStraus.PrimePositionCRTProduct
import ErdosStraus.PrimePositionCounts
import ErdosStraus.FourPrimeBothTypes
import Mathlib.Algebra.GCDMonoid.Finset

namespace ErdosStraus.PrimePositionRuns

open Finset Filter PrimePositionCounts PrimePositionResidueDensity PrimeDensityDiagonal
open scoped Topology

/-- The least common multiple of the positive integers through B. -/
def commonModulus (B : ℕ) : ℕ := (range B).lcm (fun i : ℕ => i+1)

private theorem modulus_pos (B : ℕ) : 0 < commonModulus B :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ => Nat.succ_ne_zero i)

private theorem divides_modulus {n B : ℕ} (hn : 0<n) (hb : n≤B) : n ∣ commonModulus B := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact Finset.dvd_lcm (f:=fun i : ℕ => i+1) (mem_range.mpr (by omega))

/-- Simultaneous exact equality across a rectangle of numerators and positions. -/
def doublesWindow (K J p : ℕ) : Prop :=
  ∀ k j : ℕ, 4≤k → k≤K → 0<j → j≤J →
    typeICount k p (p/k+j) = 2*typeIICount k p (p/k+j)

def richWindow (K J : ℕ) (ε : ℝ) (p : ℕ) : Prop :=
  ∀ k j : ℕ, 4≤k → k≤K → 0<j → j≤J →
    FourPrimeBothTypes.BothTypes k p (p/k+j) ((Real.log p)^ε)

theorem doubles_of_congruence {K J p : ℕ} (hp : p.Prime) (hl : K*J<p)
    (h : p ≡ 1 [MOD commonModulus (max K (K*J))]) : doublesWindow K J p := by
  intro k j hk hK hj hJ
  have kl : k*j≤K*J := Nat.mul_le_mul hK hJ
  have pos : k≤k*j := by simpa using Nat.mul_le_mul_left k (show 1≤j by omega)
  have hr := Nat.ModEq.of_dvd (divides_modulus (by omega : 0<k)
    (hK.trans (le_max_left K (K*J)))) h
  have rem : p%k=1 := by simpa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1<k)] using hr
  have hr' := Nat.ModEq.of_dvd (divides_modulus (by omega : 0<k*j-1)
    ((show k*j-1≤K*J by omega).trans (le_max_right K (K*J)))) h
  have cls : (p : ZMod (k*j-1))=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff p 1 (k*j-1)).mpr hr'
  have edge : k*(p/k+j)=p+(k*j-1) := by
    have hd := Nat.mod_add_div p k
    rw [Nat.mul_add]
    omega
  have nd : ¬ k*j-1 ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0<2) hd; omega
  simpa [nd] using exact_type_ratio_of_prime_residue_one hp (by omega : 2≤k)
    (by omega : 0<k*j-1) (by omega) edge cls

/-- On the indicated reduced progression, the simultaneous equality and
logarithmic multiplicity hold with relative density one. The external
modulus M allows any further prescribed condition p ≡ 1 mod M. -/
theorem simultaneous_doubling_density (K J M : ℕ) (hM : 0<M) :
    ∃ ε : ℝ, 0<ε ∧
      Tendsto (primeShare (fun p => p ≡ 1 [MOD M*commonModulus (max K (K*J))] ∧
        doublesWindow K J p ∧ richWindow K J ε p)) atTop
        (𝓝 (1/((M*commonModulus (max K (K*J))).totient:ℝ))) := by
  obtain ⟨ε,hε,hbad⟩ := FourPrimeBothTypes.fixed_window_both_types_density_one K J
  let E (p : ℕ) := ∃ k j : ℕ, 2≤k ∧ k≤K ∧ 0<j ∧ j≤J ∧
    ¬FourPrimeBothTypes.BothTypes k p (p/k+j) ((Real.log p)^ε)
  have exc : Tendsto (primeShare E) atTop (𝓝 0) := hbad
  let Q := M*commonModulus (max K (K*J))
  have Qpos : 0<Q := Nat.mul_pos hM (modulus_pos _)
  have base := PrimePositionCRTProduct.unrestricted Q 1 Qpos (Nat.coprime_one_right _)
    (Nat.coprime_one_left _)
  simp only [true_and] at base
  have small : Tendsto (primeShare (fun p => p≤K*J)) atTop (𝓝 0) := by
    have zero : primeShare (fun _ => False) = (fun _ => (0:ℝ)) := by funext X; simp [primeShare]
    apply zero_of_eventually_imp (F:=fun _ => False) _ (by rw [zero]; exact tendsto_const_nhds)
    filter_upwards [eventually_gt_atTop (K*J)] with p hp h
    omega
  refine ⟨ε,hε,transfer base (union_zero small exc) ?_⟩
  intro p hp hE
  refine ⟨And.left,fun h => ⟨h,?_,?_⟩⟩
  · exact doubles_of_congruence hp (lt_of_not_ge (fun hs => hE (Or.inl hs)))
      (Nat.ModEq.of_dvd (dvd_mul_left _ M) h)
  · intro k j hk hK hj hJ
    by_contra hn
    exact hE (Or.inr ⟨k,j,by omega,hK,hj,hJ,hn⟩)

#print axioms doubles_of_congruence
#print axioms simultaneous_doubling_density

end ErdosStraus.PrimePositionRuns
