import ErdosStraus.Paths
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

namespace ErdosStraus

/-- For `L = v*m`, the two end gaps are `3L` and `2L`. A divisor of
`3L+1` and a divisor of `28L+1` with sum `25v` supply the middle gaps. -/
theorem asymmetric_path_of_divisor_pair {L v m A B : ℕ}
    (hv : 0 < v) (hm : 0 < m) (hL : L = v*m)
    (hA : 0 < A) (hB : 0 < B) (hdA : A ∣ 3*L+1) (hdB : B ∣ 28*L+1)
    (hsum : A+B = 25*v) :
    FourEdges (6*L) (30*L+1) (3*L) (m*A) (m*B) (2*L) := by
  have hpos : 0 < L := hL ▸ Nat.mul_pos hv hm
  have hmiddle : m*A + m*B = 25*L := by rw [← Nat.mul_add, hsum, hL]; ring
  have hlast : 1+3*L+m*A+m*B = 28*L+1 := by omega
  have mid_dvd {C u : ℕ} (hc : C ∣ u) : m*C ∣ (6*L)*u := by
    obtain ⟨c,rfl⟩ := hc
    exact ⟨6*v*c, by rw [hL]; ring⟩
  refine ⟨by positivity, Nat.mul_pos hm hA, Nat.mul_pos hm hB, by positivity,
    by omega, ?_, ?_, ?_, ?_⟩
  · exact ⟨2*(1+3*L), by ring⟩
  · apply dvd_mul_of_dvd_left
    apply mid_dvd
    simpa [Nat.add_comm] using hdA
  · apply (edge_dvd_right_square ..).mpr
    rw [hlast, pow_two, ← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (mid_dvd hdB) _
  · exact ⟨3*(1+3*L+m*A+m*B)*(30*L+1), by ring⟩

/-- This asymmetric construction reaches arbitrarily large primes congruent
to one modulo any prescribed positive modulus. The path has a fixed ratio
of end gaps, and its middle gaps come from the divisor pair `1, 700H-1`. -/
theorem arbitrarily_large_asymmetric_path_primes (H N : ℕ) (hH : 0 < H) :
    ∃ p > N, p.Prime ∧ H ∣ p-1 ∧ ∃ L s t : ℕ,
      p = 30*L+1 ∧ FourEdges (6*L) p (3*L) s t (2*L) ∧
      Egyptian 5 p 4 ∧ Egyptian 6 p 5 := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
  let v := 28*(h+1)
  let B := 700*h+699
  let m := 75*h+74
  let a := 30*v*m+1
  let q := 30*v*B
  have hB : 0 < B := by dsimp [B]; omega
  have hv : 0 < v := by dsimp [v]; omega
  have hm : 0 < m := by dsimp [m]; omega
  have hbase : 28*(v*m)+1 = B*(84*h+83) := by dsimp [v,m,B]; ring
  have hfirst : a.Coprime (30*v) := by simp [a]
  have hsecond : a.Coprime B := by
    have hmultiple : B ∣ 14*a+1 := ⟨15*(84*h+83), by
      dsimp [a,v,m,B]; ring⟩
    exact (Nat.coprime_mul_right_add_right a 1 14).2 (by simp) |>.of_dvd_right hmultiple
  have hcop : a.Coprime q := hfirst.mul_right hsecond
  letI : NeZero q := ⟨by dsimp [q]; positivity⟩
  have hunit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 hcop
  obtain ⟨p,hp,hprime,hclass⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit (max N a)
  have hap : a ≤ p := le_trans (le_max_right N a) hp.le
  have hmod : a ≡ p [MOD q] := (ZMod.natCast_eq_natCast_iff ..).1 hclass.symm
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hap).1 hmod
  have hpform : p = a + q*j := by omega
  let w := m+B*j
  let L := v*w
  have hw : 0 < w := by dsimp [w]; omega
  have hpos : 0 < L := Nat.mul_pos hv hw
  have hend : p = 30*L+1 := by rw [hpform]; dsimp [a,q,L,w]; ring
  have hdiv : B ∣ 28*L+1 := ⟨84*h+83 + 28*v*j, by
    calc
      28*L+1 = (28*(v*m)+1) + B*(28*v*j) := by dsimp [L,w]; ring
      _ = _ := by rw [hbase]; ring⟩
  have hpath := asymmetric_path_of_divisor_pair (L:=L) hv hw rfl zero_lt_one hB
    (one_dvd _) hdiv (by dsimp [v,B]; omega)
  rw [← hend] at hpath
  have htargets := targets_of_fourEdges (K:=6*L) (p:=p) (Nat.mul_pos (by decide) hpos)
    (by rw [hend]; ring) hpath
  refine ⟨p,lt_of_le_of_lt (le_max_left N a) hp,hprime,?_,L,_,_,hend,hpath,htargets⟩
  refine ⟨30*28*w, ?_⟩
  rw [hend, Nat.add_sub_cancel]
  dsimp [L,v]
  ring

#print axioms asymmetric_path_of_divisor_pair
#print axioms arbitrarily_large_asymmetric_path_primes

end ErdosStraus
