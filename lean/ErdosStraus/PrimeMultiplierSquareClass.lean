import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace ErdosStraus.PrimeMultiplierFrontier

open Finset

/-- A unit residue can be lifted to a unit at any multiple of the modulus.
This allows extra factors to be introduced without losing coprimality. -/
theorem lift_unit {m n u : ℕ} (hm : 0 < m) (hn : 0 < n) (d : m ∣ n)
    (hu : u.Coprime m) : ∃ v : ℕ, v.Coprime n ∧ v ≡ u [MOD m] := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective d (ZMod.unitOfCoprime u hu)
  refine ⟨(v : ZMod n).val,ZMod.val_coe_unit_coprime v,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val, ← ZMod.unitsMap_val d v,
    hv, ZMod.coe_unitOfCoprime]

/-- Prescribe a square modulo M and the residue −c modulo the target gap r*q.
One lift of the square root works simultaneously at all positive moduli
through N that are not divisible by q. -/
theorem square_class {M r q c u : ℕ} (N : ℕ) (hM : 0 < M) (hr : 0 < r)
    (hq : q.Prime) (mq : M < q) (rq : r < q) (hc : 0 < c) (cq : c < q)
    (rc : r ∣ c+u^2) (hu : u.Coprime (M*r)) :
    ∃ D a : ℕ, 0 < D ∧ a.Coprime D ∧ ∀ p : ℕ, p ≡ a [MOD D] →
      p ≡ u^2 [MOD M] ∧ r*q ∣ p+c ∧
      ∀ g : ℕ, 0 < g → g ≤ N → ¬q ∣ g → ∃ v : ℕ, v.Coprime g ∧ p ≡ v^2 [MOD g] := by
  let S := (Icc 1 N).filter (fun g => ¬q ∣ g)
  let L := ∏ g ∈ S, g
  let E := M*r*L
  have lp : 0 < L := prod_pos fun g hg => (mem_Icc.mp (mem_filter.mp hg).1).1
  have ep := Nat.mul_pos (Nat.mul_pos hM hr) lp
  have co : E.Coprime q := (hq.coprime_iff_not_dvd.mpr (fun d => by
    rcases hq.dvd_mul.mp d with bad|bad
    · rcases hq.dvd_mul.mp bad with bad|bad
      · exact mq.not_ge (Nat.le_of_dvd hM bad)
      · exact rq.not_ge (Nat.le_of_dvd hr bad)
    · obtain ⟨g,hg,div⟩ := (hq.prime.dvd_finset_prod_iff id).mp bad
      exact (mem_filter.mp hg).2 div)).symm
  have me : M*r ∣ E := dvd_mul_right _ L
  obtain ⟨v,vc,vu⟩ := lift_unit (Nat.mul_pos hM hr) ep me hu
  let a := Nat.chineseRemainder co (v^2) (q-c)
  have qa : (q-c).Coprime q := (hq.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (show 0 < q-c by omega) d
    omega)).symm
  refine ⟨E*q,a.val,Nat.mul_pos ep hq.pos,Nat.coprime_mul_iff_right.mpr
    ⟨a.property.1.gcd_eq.trans (vc.pow_left 2),a.property.2.gcd_eq.trans qa⟩,?_⟩
  intro p pc
  have sq := (Nat.ModEq.of_dvd (dvd_mul_right E q) pc).trans a.property.1
  have base := (Nat.ModEq.of_dvd me sq).trans (vu.pow 2)
  have last := (Nat.ModEq.of_dvd (dvd_mul_left q E) pc).trans a.property.2
  have rd := dvd_mul_left r M
  refine ⟨Nat.ModEq.of_dvd (dvd_mul_right M r) base,?_,?_⟩
  · apply (co.coprime_dvd_left (rd.trans me)).mul_dvd_of_dvd_of_dvd
    · exact Nat.modEq_zero_iff_dvd.mp (((Nat.ModEq.of_dvd rd base).add_right c).trans
        (Nat.modEq_zero_iff_dvd.mpr (by rwa [add_comm])))
    · exact Nat.modEq_zero_iff_dvd.mp ((last.add_right c).trans
        (Nat.modEq_zero_iff_dvd.mpr (by rw [Nat.sub_add_cancel cq.le])))
  · intro g gp gb fresh
    have gl : g ∣ L := dvd_prod_of_mem id (mem_filter.mpr ⟨mem_Icc.mpr ⟨gp,gb⟩,fresh⟩)
    have ge : g ∣ E := gl.trans (dvd_mul_left L (M*r))
    exact ⟨v,vc.coprime_dvd_right ge,Nat.ModEq.of_dvd ge sq⟩

#print axioms lift_unit
#print axioms square_class

end ErdosStraus.PrimeMultiplierFrontier
