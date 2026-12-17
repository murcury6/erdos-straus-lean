import ErdosStraus.PrimePositionRatioBase
import Mathlib.NumberTheory.Multiplicity

namespace ErdosStraus.PrimePositionSevenGapOrbit

open PrimePositionThreePowerTower

/-- The offset of the i-th admissible first denominator for 28/p
from the first, when the gap runs through 3,3^7,3^13,... . -/
def offset : ℕ → ℕ
  | 0 => 0
  | i+1 => 729*offset i+78

theorem offset_eq (i : ℕ) : 28*offset i+3=3*729^i := by
  induction i with
  | zero => decide
  | succ i ih => rw [offset,pow_succ]; omega

theorem gap_eq (i : ℕ) : gap (6*i)=28*offset i+3 := by
  rw [offset_eq]
  change 3^(6*i+1)=3*729^i
  rw [pow_succ,pow_mul,show (3:ℕ)^6=729 by decide,mul_comm]

private theorem offset_le (i n : ℕ) : offset i≤offset (i+n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ,offset]; omega

/-- The offset map preserves every 7-adic congruence in both directions. -/
theorem offset_isometry (m i j : ℕ) :
    offset i ≡ offset j [MOD 7^m] ↔ i ≡ j [MOD 7^m] := by
  wlog le : i≤j generalizing i j
  · simpa only [Nat.ModEq.comm] using this j i (by omega)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.modEq_iff_dvd' (offset_le i n),Nat.modEq_iff_dvd' (by omega : i ≤ i+n),
    Nat.add_sub_cancel_left]
  let diff := offset (i+n)-offset i
  have prod : 28*diff=(3*729^i)*(729^n-1) := by
    have hi := offset_eq i
    have hj := offset_eq (i+n)
    rw [pow_add] at hj
    dsimp [diff]
    have step : 1≤729^n := Nat.one_le_pow n 729 (by decide)
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,mul_one]
    have l := offset_le i n
    have ll := Nat.mul_le_mul_left 28 l
    have last := Nat.mul_le_mul_left (3*729^i) step
    simp only [mul_one] at last
    rw [mul_assoc]
    omega
  have seven : Nat.Prime 7 := by decide
  have v28 : emultiplicity (7:ℕ) 28=1 :=
    (emultiplicity_eq_coe (n:=1)).mpr ⟨by decide,by decide⟩
  have v728 : emultiplicity (7:ℕ) (729-1)=1 :=
    (emultiplicity_eq_coe (n:=1)).mpr ⟨by decide,by decide⟩
  have lte := Nat.emultiplicity_pow_sub_pow seven (by decide) (x:=729) (y:=1)
    (by decide) (by decide) n
  simp only [one_pow,v728] at lte
  have unit : ¬7∣3*729^i := by
    rintro h
    rcases seven.dvd_mul.mp h with d|d
    · exact (by decide : ¬7∣3) d
    · exact (by decide : ¬7∣729) (seven.dvd_of_dvd_pow d)
  have v := congrArg (emultiplicity (7:ℕ)) prod
  change emultiplicity 7 (28*diff)=emultiplicity 7 ((3*729^i)*(729^n-1)) at v
  rw [emultiplicity_mul seven.prime,emultiplicity_mul seven.prime,v28,
    emultiplicity_eq_zero.mpr unit,zero_add,lte] at v
  have same := ENat.add_right_injective_of_ne_top (by simp : (1:ℕ∞)≠⊤) v
  change 7^m∣diff ↔ 7^m∣n
  rw [pow_dvd_iff_le_emultiplicity,pow_dvd_iff_le_emultiplicity,same]

/-- Each residue occurs exactly once among any full block of 7^m successive
indices, even after a translation in the actual first denominator. -/
theorem block_bijective (m start x : ℕ) :
    Function.Bijective (fun i : Fin (7^m) =>
      (⟨(x+offset (start+i))%(7^m),Nat.mod_lt _ (by positivity)⟩ : Fin (7^m))) := by
  apply Finite.injective_iff_bijective.mp
  intro i j eq
  have c : x+offset (start+i) ≡ x+offset (start+j) [MOD 7^m] := congrArg Fin.val eq
  have h := ((offset_isometry m _ _).mp (Nat.ModEq.add_left_cancel' x c)).add_left_cancel' start
  exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using h)

#print axioms offset_eq
#print axioms gap_eq
#print axioms offset_isometry
#print axioms block_bijective

end ErdosStraus.PrimePositionSevenGapOrbit
