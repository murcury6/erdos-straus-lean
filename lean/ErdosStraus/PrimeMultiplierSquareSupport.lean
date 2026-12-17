import ErdosStraus.PrimeMultiplierSquare
import ErdosStraus.PrimeMultiplierSquareClass
import ErdosStraus.PrimeMultiplierSupport

namespace ErdosStraus.PrimeMultiplierFrontier

open Finset

/-- A reduced progression of inputs in a given square class. Unlike the
identity construction, the other gaps need only see a unit square. -/
theorem isolated_in_square {M r q C u R L j : ℕ}
    (hm : 0 < M) (hr : 0 < r) (rr : r ≤ R) (rc : R < C)
    (hc : ¬4 ∣ C) (root : u.Coprime (M*r)) (compat : r ∣ C+u^2)
    (hq : q.Prime) (mq : M < q) (big : 4*C^2*R^2 < q)
    (len : L*(r*q+1) ≤ R*q) (edge : 4*j = r*q+1) (cd : C ∣ j) :
    ∃ D a : ℕ, 0 < D ∧ a.Coprime D ∧ ∀ p : ℕ, p.Prime → R*q < p →
      p ≡ a [MOD D] → p ≡ u^2 [MOD M] ∧
      (∀ i : ℕ, 0 < i → i ≤ L*j → (AtMultiplier 4 p i ↔ i = j)) ∧
      ∀ d : ℕ, d ∣ j^2 → 4*j-1 ∣ p*j+d → d = C*j := by
  have rp := hr.trans_le rr
  have cp := rp.trans rc
  have cq : C < q := lt_of_le_of_lt (by
    have := Nat.mul_le_mul_left (4*C^2) (Nat.one_le_pow 2 R rp)
    nlinarith) big
  obtain ⟨D,a,hd,ha,crt⟩ := square_class (R*q) hm hr hq mq (by omega) cp cq compat root
  refine ⟨D,a,hd,ha,?_⟩
  intro p hp high pc
  obtain ⟨base,hit,squares⟩ := crt p pc
  have res := (dvd_mul_left q r).trans hit
  refine ⟨base,?_,?_⟩
  · intro i hi bound
    have le : 4*i ≤ R*q := by
      apply le_trans (Nat.mul_le_mul_left 4 bound)
      rwa [mul_left_comm,edge]
    constructor
    · intro sol
      by_cases d : q ∣ 4*i-1
      · obtain ⟨s,hs⟩ := d
        rw [mul_comm q s] at hs
        have eq : 4*i = s*q+1 := by omega
        have sp : 0 < s := by by_contra! z; simp [show s=0 by omega] at eq
        have sl : s < R := lt_of_mul_lt_mul_right (by omega : s*q < R*q) (Nat.zero_le q)
        have size := (Nat.mul_le_mul_left (4*C^2) (Nat.pow_le_pow_left sl.le 2)).trans_lt big
        have ci := rigid_multiplier (by decide) hp hi sp cp hc eq (by omega) res size sol
        have cs : C ∣ s*q+1 := eq ▸ dvd_mul_of_dvd_right ci 4
        have cr : C ∣ r*q+1 := edge ▸ dvd_mul_of_dvd_right cd 4
        have sm := (ZMod.natCast_eq_zero_iff _ C).mpr cs
        have rm := (ZMod.natCast_eq_zero_iff _ C).mpr cr
        push_cast at sm rm
        have cast : (s : ZMod C) = r := by
          linear_combination (s : ZMod C)*rm - (r : ZMod C)*sm
        have red := (ZMod.natCast_eq_natCast_iff s r C).mp cast
        change s % C = r % C at red
        rw [Nat.mod_eq_of_lt (sl.trans rc),Nat.mod_eq_of_lt (rr.trans_lt rc)] at red
        rw [red] at eq
        omega
      · obtain ⟨v,hv,sq⟩ := squares _ (by omega) (by omega) d
        exact (square_excludes hp hi (by omega) hv sq sol).elim
    · rintro rfl
      apply atMultiplier_of_divisor_ratio (by decide) hp hi (by omega) cd (one_dvd _)
      simpa only [edge,Nat.add_sub_cancel,one_mul] using hit
  · intro d hd test
    have size := (Nat.mul_le_mul_left (4*C^2) (Nat.pow_le_pow_left rr 2)).trans_lt big
    rw [edge,Nat.add_sub_cancel] at test
    exact rigid_divisor (by decide) hr cp hc edge res size hd ((dvd_mul_left q r).trans test)

/-- Pick the large prime so that the normalized product has the requested
residue, and absorbs all the auxiliary square factors at once. -/
private theorem square_prime {w n r : ℕ} (hw : 0 < w) (hn : 0 < n)
    (co : w.Coprime n) (rn : r.Coprime n) (N : ℕ) :
    ∃ q : ℕ, N < q ∧ q.Prime ∧ q ≡ 1 [MOD w] ∧ n ∣ r*q+1 := by
  letI : NeZero n := ⟨hn.ne'⟩
  let t := -(ZMod.unitOfCoprime r rn)⁻¹
  let a := Nat.chineseRemainder co 1 (t : ZMod n).val
  have ac : a.val.Coprime (w*n) := Nat.coprime_mul_iff_right.mpr
    ⟨a.property.1.gcd_eq.trans (Nat.coprime_one_left _),
     a.property.2.gcd_eq.trans (ZMod.val_coe_unit_coprime t)⟩
  letI : NeZero (w*n) := ⟨(Nat.mul_pos hw hn).ne'⟩
  obtain ⟨q,high,hq,eq⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime a.val _).mpr ac) N
  have pc := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
  refine ⟨q,high,hq,(Nat.ModEq.of_dvd (dvd_mul_right w n) pc).trans a.property.1,?_⟩
  have last := (Nat.ModEq.of_dvd (dvd_mul_left n w) pc).trans a.property.2
  have qt : (q : ZMod n) = t := ((ZMod.natCast_eq_natCast_iff ..).mpr last).trans
    (ZMod.natCast_zmod_val _)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [qt,← ZMod.coe_unitOfCoprime r rn]
  let b := ZMod.unitOfCoprime r rn
  change (b : ZMod n) * (-(↑(b⁻¹) : ZMod n)) + 1 = 0
  simp

/-- One value j, prescribed modulo W, for all square classes of the prime
input modulo M simultaneously. Each class has its own reduced progression.
The isolation factor and the lower bound on j are arbitrary. -/
theorem all_square_classes {M W L : ℕ} (hm : 0 < M) (hw : 0 < W) (hl : 0 < L)
    (A B : ℕ) :
    ∃ j : ℕ, B < j ∧ j ≡ A [MOD W] ∧ ∀ u : ℕ, u.Coprime M →
      ∃ D a N : ℕ, 0 < D ∧ a.Coprime D ∧ ∀ p : ℕ, p.Prime → N < p →
        p ≡ a [MOD D] → p ≡ u^2 [MOD M] ∧ Egyptian 4 p 3 ∧
        ∀ i : ℕ, 0 < i → i ≤ L*j → (AtMultiplier 4 p i ↔ i = j) := by
  let w := 4*W
  let r := 4*(A+W)-1
  let R := 2*L*r
  let e := w*(2*L+2)
  let c := e*r-1
  have wp : 0 < w := by dsimp [w]; omega
  have rp : 0 < r := by dsimp [r]; omega
  have rr : r ≤ R := Nat.le_mul_of_pos_left _ (by omega)
  have er : 2*L+2 ≤ e := Nat.le_mul_of_pos_left _ wp
  have ep : 0 < e := by omega
  have cr : R < c := by
    have up := Nat.mul_le_mul_right r er
    rw [add_mul] at up
    dsimp [R,c]
    omega
  have cp : 0 < c := by omega
  have ce : c+1 = e*r := Nat.sub_add_cancel (Nat.mul_pos ep rp)
  have ec : (e*r).Coprime c :=
    (Nat.coprime_self_sub_right (Nat.mul_pos ep rp)).mpr (Nat.coprime_one_right _)
  let T := M*r*w
  have tp : 0 < T := Nat.mul_pos (Nat.mul_pos hm rp) wp
  have mt : M*r ∣ T := dvd_mul_right _ _
  have wt : w ∣ T := dvd_mul_left _ _
  have rt := (dvd_mul_left r M).trans mt
  have lifts (u : ℕ) : ∃ v : ℕ, v.Coprime T ∧ (u.Coprime M → v ≡ u [MOD M]) := by
    by_cases co : u.Coprime M
    · obtain ⟨v,hv,eq⟩ := lift_unit hm tp ((dvd_mul_right M r).trans mt) co
      exact ⟨v,hv,fun _ => eq⟩
    · exact ⟨1,Nat.coprime_one_left _,fun h => (co h).elim⟩
  choose v hv hmod using lifts
  let U := ∏ u ∈ range M, (v u)^2
  have tu : T.Coprime U := Nat.coprime_prod_right_iff.mpr
    (fun u _ => (hv u).symm.pow_right 2)
  have wu := tu.coprime_dvd_left wt
  have up : 0 < U := by
    by_contra! z
    rw [show U = 0 by omega,Nat.coprime_zero_right] at wu
    dsimp [w] at wu
    omega
  let n := c*U
  have np := Nat.mul_pos cp up
  have wn : w.Coprime n := Nat.coprime_mul_iff_right.mpr
    ⟨ec.coprime_dvd_left ((dvd_mul_right w (2*L+2)).trans (dvd_mul_right e r)),wu⟩
  have rn : r.Coprime n := Nat.coprime_mul_iff_right.mpr
    ⟨ec.coprime_dvd_left (dvd_mul_left r e),tu.coprime_dvd_left rt⟩
  obtain ⟨q,high,hq,one,qn⟩ := square_prime wp np wn rn (M+4*B+4*n^2*R^2)
  have cls : r*q+1 ≡ 4*A [MOD 4*W] := by
    have h := (one.mul_left r).add_right 1
    rw [mul_one,show r+1 = 4*A+4*W by dsimp [r]; omega] at h
    exact h.trans (by simp [Nat.ModEq,w])
  have div4 : 4 ∣ r*q+1 :=
    Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.of_dvd (dvd_mul_right 4 W) cls).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 4 A)))
  obtain ⟨j,edge⟩ := div4
  have jb : B < j := by
    have := Nat.le_mul_of_pos_left q rp
    omega
  have four := wn.coprime_dvd_left (dvd_mul_right 4 W)
  have nj : n ∣ j := four.symm.dvd_of_dvd_mul_left (edge ▸ qn)
  have len : L*(r*q+1) ≤ R*q := by
    have pq := Nat.mul_pos rp hq.pos
    calc
      _ ≤ L*(2*(r*q)) := Nat.mul_le_mul_left L (by omega)
      _ = R*q := by dsimp [R]; ring
  refine ⟨j,jb,Nat.ModEq.mul_left_cancel' (by decide : 4 ≠ 0) (by rwa [← edge]),?_⟩
  intro u hu
  let z := v (u % M)
  let C := c*z^2
  have zd : z^2 ∣ U := dvd_prod_of_mem (fun i => (v i)^2) (mem_range.mpr (Nat.mod_lt u hm))
  have cn : C ∣ n := Nat.mul_dvd_mul (dvd_refl c) zd
  have co := four.coprime_dvd_right cn
  have av : ¬4 ∣ C := by
    intro d
    have := co.coprime_dvd_right d
    exact (by decide : ¬Nat.Coprime 4 4) this
  have cpos : 0 < C := Nat.pos_of_dvd_of_pos cn np
  have sc : R < C := cr.trans_le (Nat.le_of_dvd cpos (dvd_mul_right _ _))
  have sz : 4*C^2*R^2 < q := by
    have le : C^2 ≤ n^2 := Nat.pow_le_pow_left (Nat.le_of_dvd np cn) 2
    exact (Nat.mul_le_mul_right (R^2) (Nat.mul_le_mul_left 4 le)).trans_lt (by omega)
  have comp : r ∣ C+z^2 := by
    rw [show C+z^2 = (c+1)*z^2 by dsimp [C]; ring,ce]
    exact dvd_mul_of_dvd_left (dvd_mul_left r e) _
  have root : z.Coprime (M*r) := (hv _).coprime_dvd_right mt
  have red := Nat.mod_modEq u M
  have zu : z ≡ u [MOD M] := (hmod _ (red.gcd_eq.trans hu)).trans red
  obtain ⟨D,a,hd,ha,cert⟩ := isolated_in_square hm rp rr sc av root comp hq
    (by omega) sz len edge.symm (cn.trans nj)
  refine ⟨D,a,R*q,hd,ha,?_⟩
  intro p hprime large pc
  obtain ⟨base,only,_⟩ := cert p hprime large pc
  have hit := (only j (by omega) (Nat.le_mul_of_pos_left _ hl)).mpr rfl
  exact ⟨base.trans (zu.pow 2),atMultiplier_egyptian hprime.pos (by omega) hit,only⟩

#print axioms isolated_in_square
#print axioms all_square_classes

end ErdosStraus.PrimeMultiplierFrontier
