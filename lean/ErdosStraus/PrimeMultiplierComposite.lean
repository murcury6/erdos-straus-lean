import ErdosStraus.PrimeMultiplierLaw

namespace ErdosStraus.PrimeMultiplierFrontier

open Finset PrimeMultiplierLaw

/-- The exact divisibility constraint on a common product. -/
def searchLcm (K : ℕ) := (Icc 4 K).lcm id

private theorem fresh_gap {H r q t : ℕ} (hr : r < H) (hq : 0<q)
    (ht : 1≤t) (htH : H∣t) (edge : H∣r*q+1) (before : t≤r*q) :
    ¬q∣t-1 := by
  rintro ⟨x,hx⟩
  have hx' : t=x*q+1 := by rw [mul_comm] at hx; omega
  have xlt : x<r := by
    by_contra! le
    have := Nat.mul_le_mul_right q le
    omega
  have xmod := (ZMod.natCast_eq_zero_iff (x*q+1) H).mpr (hx' ▸ htH)
  have rmod := (ZMod.natCast_eq_zero_iff (r*q+1) H).mpr edge
  push_cast at xmod rmod
  have cast : (x:ZMod H)=r := by linear_combination (x:ZMod H)*rmod-(r:ZMod H)*xmod
  have m := (ZMod.natCast_eq_natCast_iff x r H).mp cast
  change x%H=r%H at m
  rw [Nat.mod_eq_of_lt (xlt.trans hr),Nat.mod_eq_of_lt hr] at m
  omega

/-- Each small cofactor r selects an infinite sequence of composite gaps
whose successor is an exact common minimum on a reduced prime progression.
The lower obstruction checks every common product, including composite edges. -/
theorem composite_progression_with_individual_minima {K M r q : ℕ} (hK : 4≤K) (hM : 0<M)
    (hr : 1<r) (small : r<searchLcm K) (hq : q.Prime) (rq : r<q) (mq : M<q)
    (edge : searchLcm K*(r-1)∣r*q+1) :
    ∃ D a : ℕ, 0<D ∧ a.Coprime D ∧ ∀ p : ℕ, p.Prime → r*q<p →
      p ≡ a [MOD D] → p ≡ 1 [MOD M] ∧ ¬Hit K (r*q) p ∧ Hit K (r*q+1) p ∧
        ∀ k ∈ Icc 4 K, r<k → ∀ j : ℕ, 0<j → k*j≤r*q → ¬AtMultiplier k p j := by
  let S := (Icc 1 (r*q)).filter (fun g => ¬q∣g)
  let L := ∏ g ∈ S,g
  let E := M*r*L
  have Lpos : 0<L := prod_pos fun g hg => (mem_Icc.mp (mem_filter.mp hg).1).1
  have Epos : 0<E := Nat.mul_pos (Nat.mul_pos hM (by omega)) Lpos
  have rpos : 0<r := by omega
  have rco : r.Coprime q := (hq.coprime_iff_not_dvd.mpr
    (fun d => rq.not_ge (Nat.le_of_dvd rpos d))).symm
  have eco : E.Coprime q := (hq.coprime_iff_not_dvd.mpr (fun d => by
    rcases hq.dvd_mul.mp d with bad|bad
    · rcases hq.dvd_mul.mp bad with bad|bad
      · exact mq.not_ge (Nat.le_of_dvd hM bad)
      · exact rq.not_ge (Nat.le_of_dvd rpos bad)
    · obtain ⟨g,hg,div⟩ := (hq.prime.dvd_finset_prod_iff id).mp bad
      exact (mem_filter.mp hg).2 div)).symm
  let a := Nat.chineseRemainder eco 1 (q-(r-1))
  have apos : 0<q-(r-1) := by omega
  have res : (q-(r-1)).Coprime q := (hq.coprime_iff_not_dvd.mpr
    (fun d => by have := Nat.le_of_dvd apos d; omega)).symm
  refine ⟨E*q,a.val,Nat.mul_pos Epos hq.pos,Nat.coprime_mul_iff_right.mpr
    ⟨a.property.1.gcd_eq.trans (Nat.coprime_one_left _),a.property.2.gcd_eq.trans res⟩,?_⟩
  intro p hp big pc
  have early := (Nat.ModEq.of_dvd (dvd_mul_right E q) pc).trans a.property.1
  have last := (Nat.ModEq.of_dvd (dvd_mul_left q E) pc).trans a.property.2
  have ed : searchLcm K∣r*q+1 := (dvd_mul_right _ _).trans edge
  have mE : M∣E := (dvd_mul_right M r).trans (dvd_mul_right _ L)
  have rE : r∣E := (dvd_mul_left r M).trans (dvd_mul_right _ L)
  have lower {k j : ℕ} (hk : 4≤k) (hj : 0<j) (before : k*j≤r*q)
      (fresh : ¬q∣k*j-1) : ¬AtMultiplier k p j := by
    have t4 : k≤k*j := by simpa using Nat.mul_le_mul_left k (show 1≤j by omega)
    have mem : k*j-1∈S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,fresh⟩
    have dL : k*j-1∣L := dvd_prod_of_mem id mem
    exact identity_excludes hk hp hj (by omega)
      (Nat.ModEq.of_dvd (dL.trans (dvd_mul_left L (M*r))) early)
  refine ⟨Nat.ModEq.of_dvd mE early,?_,?_,?_⟩
  · rintro ⟨t,ht,run⟩
    obtain ⟨tpos,tmax⟩ := mem_Icc.mp ht
    have common : searchLcm K∣t := lcm_dvd (fun k hk => (run k hk).1)
    obtain ⟨div,yes⟩ := run 4 (mem_Icc.mpr ⟨le_rfl,hK⟩)
    have eq := Nat.mul_div_cancel' div
    have t4 := Nat.le_of_dvd tpos div
    have jpos : 0<t/4 := Nat.div_pos t4 (by decide)
    have fresh := fresh_gap small hq.pos tpos common ed tmax
    exact lower (by decide : 4≤4) jpos (by omega) (by simpa only [eq] using fresh) yes
  · refine ⟨r*q+1,mem_Icc.mpr ⟨by omega,le_rfl⟩,?_⟩
    intro k hk
    have kH : k∣searchLcm K := dvd_lcm (f:=id) hk
    have kd := kH.trans ed
    have kj := Nat.mul_div_cancel' kd
    have k4 := (mem_Icc.mp hk).1
    have jp : 0<(r*q+1)/k := Nat.div_pos (Nat.le_of_dvd (by omega) kd) (by omega)
    have div : r-1∣(r*q+1)/k := by
      obtain ⟨v,hv⟩ := kH
      obtain ⟨w,hw⟩ := edge
      refine ⟨v*w,?_⟩
      apply Nat.eq_of_mul_eq_mul_left (show 0<k by omega)
      rw [kj,hw,hv]
      ring
    have rr : r∣p+(r-1) := Nat.modEq_zero_iff_dvd.mp
      (((Nat.ModEq.of_dvd rE early).add_right (r-1)).trans (by
        rw [show 1+(r-1)=r by omega]
        exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    have qr : q∣p+(r-1) := Nat.modEq_zero_iff_dvd.mp
      ((last.add_right (r-1)).trans (by
        rw [Nat.sub_add_cancel (show r-1≤q by omega)]
        exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    refine ⟨kd,atMultiplier_of_divisor_ratio k4 hp jp (by omega) div (one_dvd _) ?_⟩
    simpa [kj] using rco.mul_dvd_of_dvd_of_dvd rr qr
  · intro k hk rk j hj before
    have kH : k∣searchLcm K := dvd_lcm (f:=id) hk
    exact lower (mem_Icc.mp hk).1 hj before
      (fresh_gap rk hq.pos (Nat.mul_pos (by omega) hj) (dvd_mul_right k j) (kH.trans ed) before)

/-- The reduced class certifying a positive jump at a composite edge. -/
theorem composite_progression {K M r q : ℕ} (hK : 4≤K) (hM : 0<M)
    (hr : 1<r) (small : r<searchLcm K) (hq : q.Prime) (rq : r<q) (mq : M<q)
    (edge : searchLcm K*(r-1)∣r*q+1) :
    ∃ D a : ℕ, 0<D ∧ a.Coprime D ∧ ∀ p : ℕ, p.Prime → r*q<p →
      p ≡ a [MOD D] → p ≡ 1 [MOD M] ∧ ¬Hit K (r*q) p ∧ Hit K (r*q+1) p := by
  obtain ⟨D,a,hD,co,run⟩ := composite_progression_with_individual_minima hK hM hr small hq rq mq edge
  refine ⟨D,a,hD,co,?_⟩
  intro p hp big c
  obtain ⟨base,no,yes,_⟩ := run p hp big c
  exact ⟨base,no,yes⟩

#print axioms composite_progression_with_individual_minima
#print axioms composite_progression

/-- Every allowable cofactor supplies arbitrarily large prime q, hence
arbitrarily large composite gaps carrying the specified local minimum. -/
theorem unbounded_composite_progressions {K M r : ℕ} (hK : 4≤K) (hM : 0<M)
    (hr : 1<r) (small : r<searchLcm K) (rc : r.Coprime (searchLcm K)) (B : ℕ) :
    ∃ q : ℕ, B<q ∧ q.Prime ∧ ∃ D a : ℕ, 0<D ∧ a.Coprime D ∧
      ∀ p : ℕ, p.Prime → r*q<p → p ≡ a [MOD D] →
        p ≡ 1 [MOD M] ∧ ¬Hit K (r*q) p ∧ Hit K (r*q+1) p := by
  let N := searchLcm K*(r-1)
  have co : r.Coprime N := Nat.coprime_mul_iff_right.mpr
    ⟨rc,(Nat.coprime_self_sub_right (show 1≤r by omega)).mpr (Nat.coprime_one_right _)⟩
  let u := ZMod.unitOfCoprime r co
  letI : NeZero N := ⟨(Nat.mul_pos (show 0<searchLcm K by omega) (show 0<r-1 by omega)).ne'⟩
  obtain ⟨q,big,prime,res⟩ := Nat.forall_exists_prime_gt_and_eq_mod u⁻¹.isUnit.neg
    (max B (max r M))
  have edge : N∣r*q+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast
    rw [res,←ZMod.coe_unitOfCoprime r co]
    change (u:ZMod N)*(-(↑(u⁻¹):ZMod N))+1=0
    simp)
  have bq := (le_max_left B (max r M)).trans_lt big
  have h := (le_max_right B (max r M)).trans_lt big
  exact ⟨q,bq,prime,composite_progression hK hM hr small prime
    ((le_max_left r M).trans_lt h) ((le_max_right r M).trans_lt h) edge⟩

#print axioms unbounded_composite_progressions

end ErdosStraus.PrimeMultiplierFrontier
