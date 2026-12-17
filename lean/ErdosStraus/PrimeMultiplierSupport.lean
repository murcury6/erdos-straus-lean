import ErdosStraus.PrimeMultiplierCompositeAtoms
import ErdosStraus.PrimeMultiplierRigidity

namespace ErdosStraus.PrimeMultiplierFrontier

open Finset PrimeMultiplierLaw PrimeMultiplierAtoms PrimeMultiplierCompositeAtoms

/-- At each numerator in the range, the least multiplier has product exactly T. -/
def JointMinimum (K T p : ℕ) : Prop :=
  ∀ k ∈ Icc 4 K, ∃ j : ℕ, 0 < j ∧ k*j = T ∧ AtMultiplier k p j ∧
    ∀ i : ℕ, 0 < i → i < j → ¬AtMultiplier k p i

theorem JointMinimum.first {K t p : ℕ} (h : JointMinimum K (t+1) p) (hK : 4 ≤ K) :
    First K t p := by
  constructor
  · refine ⟨t+1,mem_Icc.mpr ⟨by omega,le_rfl⟩,?_⟩
    intro k hk
    obtain ⟨j,_,eq,yes,_⟩ := h k hk
    have pos : 0 < k := lt_of_lt_of_le (by decide : 0 < 4) (mem_Icc.mp hk).1
    exact ⟨⟨j,eq.symm⟩,by rwa [← eq,Nat.mul_div_cancel_left _ pos]⟩
  · rintro ⟨u,hu,run⟩
    obtain ⟨j,_,eq,_,early⟩ := h 4 (mem_Icc.mpr ⟨le_rfl,hK⟩)
    obtain ⟨dvd,yes⟩ := run 4 (mem_Icc.mpr ⟨le_rfl,hK⟩)
    obtain ⟨h1,h2⟩ := mem_Icc.mp hu
    have := Nat.mul_div_cancel' dvd
    exact early (u/4) (by omega) (by omega) yes

/-- Force the identity at all earlier gaps not divisible by q. At q itself
use the residue -c. The condition r ∣ c+1 combines these at the target gap. -/
private theorem support_class {M r q c : ℕ} (R : ℕ) (hM : 0 < M) (hr : 0 < r)
    (hq : q.Prime) (mq : M < q) (rq : r < q) (hc : 0 < c) (cq : c < q)
    (rc : r ∣ c+1) :
    ∃ D a : ℕ, 0 < D ∧ a.Coprime D ∧ ∀ p : ℕ, p ≡ a [MOD D] →
      p ≡ 1 [MOD M] ∧ r*q ∣ p+c ∧
      ∀ g : ℕ, 0 < g → g ≤ R*q → ¬q ∣ g → p ≡ 1 [MOD g] := by
  let S := (Icc 1 (R*q)).filter (fun g => ¬q ∣ g)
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
  let a := Nat.chineseRemainder co 1 (q-c)
  have qa : (q-c).Coprime q := (hq.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (show 0 < q-c by omega) d
    omega)).symm
  refine ⟨E*q,a.val,Nat.mul_pos ep hq.pos,Nat.coprime_mul_iff_right.mpr
    ⟨a.property.1.gcd_eq.trans (Nat.coprime_one_left _),a.property.2.gcd_eq.trans qa⟩,?_⟩
  intro p pc
  have one := (Nat.ModEq.of_dvd (dvd_mul_right E q) pc).trans a.property.1
  have last := (Nat.ModEq.of_dvd (dvd_mul_left q E) pc).trans a.property.2
  have rd : r ∣ E := (dvd_mul_left r M).trans (dvd_mul_right _ L)
  refine ⟨Nat.ModEq.of_dvd ((dvd_mul_right M r).trans (dvd_mul_right _ L)) one,?_,?_⟩
  · apply (co.coprime_dvd_left rd).mul_dvd_of_dvd_of_dvd
    · exact Nat.modEq_zero_iff_dvd.mp (((Nat.ModEq.of_dvd rd one).add_right c).trans
        (Nat.modEq_zero_iff_dvd.mpr (by rwa [add_comm])))
    · exact Nat.modEq_zero_iff_dvd.mp ((last.add_right c).trans
        (Nat.modEq_zero_iff_dvd.mpr (by rw [Nat.sub_add_cancel cq.le])))
  · intro g gp gb fresh
    have gl : g ∣ L := dvd_prod_of_mem id (mem_filter.mpr ⟨mem_Icc.mpr ⟨gp,gb⟩,fresh⟩)
    exact Nat.ModEq.of_dvd (gl.trans (dvd_mul_left L (M*r))) one

/-- There is just one working multiplier through L times the first one.
The statement holds simultaneously for every numerator in the interval. -/
def Isolated (K T L p : ℕ) : Prop :=
  ∀ k ∈ Icc 4 K, ∃ j : ℕ, 0 < j ∧ k*j = T ∧
    ∀ i : ℕ, 0 < i → i ≤ L*j → (AtMultiplier k p i ↔ i = j)

theorem Isolated.joint {K T L p : ℕ} (h : Isolated K T L p) (hL : 0 < L) :
    JointMinimum K T p := by
  intro k hk
  obtain ⟨j,pos,eq,run⟩ := h k hk
  have large : j ≤ L*j := Nat.le_mul_of_pos_left j hL
  exact ⟨j,pos,eq,(run j pos large).mpr rfl,
    fun i hi lt hi' => lt.ne ((run i hi (lt.le.trans large)).mp hi')⟩

/-- No restriction on the size of the cofactor r compared to the numerators.
The rigidity lemma rules out all competing gaps s*q on both sides of r*q. -/
theorem cofactor_minima {K M r q c R L : ℕ} (hM : 0 < M) (hr : 0 < r)
    (rangeR : r ≤ R) (hc : R < c) (rc : r ∣ c+1) (avoid : ∀ k ∈ Icc 4 K, ¬k ∣ c)
    (hq : q.Prime) (mq : M < q) (big : 4*c^2*R^2 < q) (len : L*(r*q+1) ≤ R*q)
    (edge : searchLcm K*c ∣ r*q+1) :
    ∃ D a : ℕ, 0 < D ∧ a.Coprime D ∧ ∀ p : ℕ, p.Prime → R*q < p →
      p ≡ a [MOD D] → p ≡ 1 [MOD M] ∧ Isolated K (r*q+1) L p := by
  have rp := hr.trans_le rangeR
  have cp := rp.trans hc
  have cq : c < q := lt_of_le_of_lt (by
    have cr := Nat.mul_le_mul_left (4*c^2) (Nat.one_le_pow 2 R rp)
    nlinarith) big
  obtain ⟨D,a,hd,ha,cert⟩ := support_class R hM hr hq mq (by omega) cp cq rc
  refine ⟨D,a,hd,ha,?_⟩
  intro p hp high pc
  obtain ⟨base,cong,early⟩ := cert p pc
  refine ⟨base,?_⟩
  intro k hk
  have k4 := (mem_Icc.mp hk).1
  have kh : k ∣ searchLcm K := dvd_lcm (f:=id) hk
  obtain ⟨v,hv⟩ := (Nat.mul_dvd_mul kh (dvd_refl c)).trans edge
  have eq : k*(c*v) = r*q+1 := by rw [← mul_assoc,← hv]
  have jp : 0 < c*v := Nat.pos_of_mul_pos_left (by rw [eq]; omega : 0 < k*(c*v))
  refine ⟨c*v,jp,eq,?_⟩
  intro i hi lt
  have before : k*i ≤ R*q := by
    apply le_trans (Nat.mul_le_mul_left k lt)
    rwa [mul_left_comm,eq]
  constructor
  · intro hit
    have low : 4 ≤ k*i := k4.trans (by simpa using Nat.mul_le_mul_left k (show 1 ≤ i by omega))
    by_cases dvd : q ∣ k*i-1
    · obtain ⟨s,hs⟩ := dvd
      have sg : k*i = s*q+1 := by rw [mul_comm q s] at hs; omega
      have sp : 0 < s := by by_contra! z; simp [show s = 0 by omega] at sg; omega
      have sr : s < R := lt_of_mul_lt_mul_right (by omega : s*q < R*q) (Nat.zero_le q)
      have size := (Nat.mul_le_mul_left (4*c^2) (Nat.pow_le_pow_left sr.le 2)).trans_lt big
      have ci := rigid_multiplier k4 hp hi sp cp (avoid k hk) sg (by omega)
        ((dvd_mul_left q r).trans cong) size hit
      have cs : c ∣ s*q+1 := sg ▸ (dvd_mul_of_dvd_right ci k)
      have cr : c ∣ r*q+1 := (dvd_mul_left c (searchLcm K)).trans edge
      have sm := (ZMod.natCast_eq_zero_iff _ c).mpr cs
      have rm := (ZMod.natCast_eq_zero_iff _ c).mpr cr
      push_cast at sm rm
      have cast : (s : ZMod c) = r := by
        linear_combination (s : ZMod c)*rm - (r : ZMod c)*sm
      have red := (ZMod.natCast_eq_natCast_iff s r c).mp cast
      change s % c = r % c at red
      rw [Nat.mod_eq_of_lt (sr.trans hc), Nat.mod_eq_of_lt (rangeR.trans_lt hc)] at red
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) (by rw [sg,red,eq])
    · exact (identity_excludes k4 hp hi (by omega) (early _ (by omega) (by omega) dvd) hit).elim
  · rintro rfl
    apply atMultiplier_of_divisor_ratio k4 hp jp (by omega) (dvd_mul_right c v) (one_dvd _)
    simpa only [eq,Nat.add_sub_cancel,one_mul] using cong

#print axioms JointMinimum.first
#print axioms Isolated.joint
#print axioms cofactor_minima

end ErdosStraus.PrimeMultiplierFrontier
