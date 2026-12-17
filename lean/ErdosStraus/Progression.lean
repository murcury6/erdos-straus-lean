import ErdosStraus.GeometricExpansion

namespace ErdosStraus.Geometric

/-- Every stripped denominator belongs to the progression starting at x with
    ratio b/a. The largest and smallest occupied positions are included.
    Subtracting the minimum exponent and reversing orientation allow this
    representation for arbitrary integer exponents of a positive rational. -/
def InProgression (p : ℕ) (ds : List ℕ) : Prop :=
  ∃ a b x e : ℕ, 0 < b ∧ b < a ∧ a.Coprime b ∧ 0 < x ∧
    (∃ d ∈ ds, strip p d = x) ∧ (∃ d ∈ ds, strip p d * a^e = x*b^e) ∧
    ∀ d ∈ ds, ∃ j ≤ e, strip p d * a^j = x*b^j

/-- The two extreme entries and all intervening exponents for a fixed b/a. -/
def PositionsAt (p : ℕ) (ds : List ℕ) (a b : ℕ) : Prop :=
  ∃ x e : ℕ, 0<x ∧ (∃ d∈ds, strip p d=x) ∧ (∃ d∈ds, strip p d*a^e=x*b^e) ∧
    ∀ d∈ds, ∃ j≤e, strip p d*a^j=x*b^j

/-- The marked block presentation with its base retained. -/
def BlocksAt (p : ℕ) (ds : List ℕ) (a b : ℕ) : Prop :=
  ∃ G : ℕ, ∃ u : Block, ∃ s : Steps, 0<G ∧ 0<u.size ∧ valid s ∧
    ds.Perm (denominators p a b G u s) ∧
    (denominators p a b G u s).map (strip p)=denominators 1 a b G u s
private theorem one_block {p v : ℕ} {ds : List ℕ}
    (hv : ∀ d ∈ ds, strip p d = v) :
    ∃ u : Block, u.size = ds.length ∧ ds.Perm (blockDenominators p v u) ∧
      (blockDenominators p v u).map (strip p) = blockDenominators 1 v u := by
  let f := ds.filter fun d => decide (¬p ∣ d)
  let m := ds.filter fun d => !(decide (¬p ∣ d))
  have hperm : ds.Perm (f++m) := (List.filter_append_perm _ _).symm
  have hfree : f = List.replicate f.length v := by
    apply List.eq_replicate_of_mem
    intro d hd
    obtain ⟨hd,hn⟩ := List.mem_filter.mp hd
    have hn' : ¬p ∣ d := of_decide_eq_true hn
    simpa [strip,hn'] using hv _ hd
  have hmark : m = List.replicate m.length (p*v) := by
    apply List.eq_replicate_of_mem
    intro d hd
    obtain ⟨hd,hn⟩ := List.mem_filter.mp hd
    have hm : p ∣ d := by simpa using hn
    have := markFactor_mul_strip p d
    simpa [markFactor,hm,hv _ hd] using this.symm
  let u : Block := ⟨f.length,m.length⟩
  have heq : ds.Perm (blockDenominators p v u) := by
    change ds.Perm (List.replicate f.length v ++ List.replicate m.length (p*v))
    rw [← hfree, ← hmark]; exact hperm
  refine ⟨u,by simpa [u,Block.size] using hperm.length_eq.symm,heq,?_⟩
  simp only [blockDenominators,one_mul,← List.replicate_add]
  apply List.eq_replicate_iff.mpr
  refine ⟨by simp,?_⟩
  intro z hz
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hz
  exact hv d (heq.mem_iff.mpr hd)

private theorem group_progression {p a b : ℕ} (hb : 0<b) (hba : b<a)
    (e G : ℕ) (hg : 0<G) (ds : List ℕ)
    (hlast : ∃ d ∈ ds, strip p d = G*b^e)
    (hall : ∀ d ∈ ds, ∃ j ≤ e, strip p d = G*a^(e-j)*b^j) :
    ∃ g u s, g + span s = e ∧ 0 < Block.size u ∧ valid s ∧
      ds.Perm (denominators p a b (G*b^g) u s) ∧
      (denominators p a b (G*b^g) u s).map (strip p) = denominators 1 a b (G*b^g) u s ∧
      (∀ d ∈ ds, strip p d = G*a^e → g=0) := by
  induction e generalizing G ds with
  | zero =>
    have hv : ∀ d ∈ ds, strip p d = G := by
      intro d hd
      obtain ⟨j,hj,he⟩ := hall d hd
      simpa [show j=0 by omega] using he
    obtain ⟨u,hlen,hperm,hstrip⟩ := one_block hv
    obtain ⟨d,hd,_⟩ := hlast
    have hpos : 0 < ds.length := List.length_pos_of_mem hd
    exact ⟨0,u,[],rfl,by omega, trivial,by simpa [denominators] using hperm,
      by simpa [denominators] using hstrip,by simp⟩
  | succ e ih =>
    let v := G*a^(e+1)
    let pred := fun d => decide (strip p d = v)
    let fst := ds.filter pred
    let rst := ds.filter (fun d => !(pred d))
    have hpart : ds.Perm (fst++rst) := (List.filter_append_perm _ _).symm
    have hfst : ∀ d ∈ fst, strip p d = v := by
      intro d hd; exact of_decide_eq_true (List.mem_filter.mp hd).2
    have hrst {d} : d ∈ rst ↔ d ∈ ds ∧ strip p d ≠ v := by simp [rst,pred]
    have ha : 0<a := by omega
    have hne : G*b^(e+1) ≠ v := by
      apply ne_of_lt
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hba (by omega)) hg
    obtain ⟨last,hl,hlv⟩ := hlast
    have hlast' : ∃ d ∈ rst, strip p d = (G*b)*b^e :=
      ⟨last,hrst.mpr ⟨hl,hlv ▸ hne⟩,by rw [hlv,pow_succ]; ring⟩
    have hall' : ∀ d ∈ rst, ∃ j ≤ e, strip p d = (G*b)*a^(e-j)*b^j := by
      intro d hd
      obtain ⟨hds,hne'⟩ := hrst.mp hd
      obtain ⟨j,hj,he⟩ := hall d hds
      cases j with
      | zero => exact False.elim (hne' (by simpa [v] using he))
      | succ j =>
        refine ⟨j,by omega,?_⟩
        rw [he,Nat.succ_sub_succ,pow_succ b]; ring
    obtain ⟨g,u,s,hspan,hu,hvalid,hperm,hmap,_⟩ := ih (G*b) (by positivity) rst hlast' hall'
    have hmul : (G*b)*b^g = G*b^(g+1) := by rw [pow_succ]; ring
    rw [hmul] at hperm hmap
    by_cases hempty : fst = []
    · refine ⟨g+1,u,s,by omega,hu,hvalid,?_,hmap,?_⟩
      · exact (by simpa [hempty] using hpart : ds.Perm rst).trans hperm
      · intro d hd he
        have : d ∈ fst := List.mem_filter.mpr ⟨hd,decide_eq_true he⟩
        simp_all
    · obtain ⟨w,hw,hwperm,hwmap⟩ := one_block hfst
      have hwpos := List.length_pos_iff.mpr hempty
      refine ⟨0,w,(g+1,u)::s,by simp [span]; omega,by omega,⟨by omega,hu,hvalid⟩,?_,?_,by simp⟩
      · simp only [pow_zero,mul_one,denominators,show g+1+span s=e+1 by omega]
        exact hpart.trans (hwperm.append hperm)
      · simp only [pow_zero,mul_one,denominators,show g+1+span s=e+1 by omega,List.map_append]
        rw [hmap]
        exact congrArg (· ++ _) hwmap

theorem blocksAt_of_positionsAt {p a b : ℕ} {ds : List ℕ} (hb : 0<b) (hba : b<a)
    (hcop : a.Coprime b) (h : PositionsAt p ds a b) : BlocksAt p ds a b := by
  obtain ⟨x,e,hx,⟨d₀,hm₀,he₀⟩,⟨d₁,hm₁,he₁⟩,hall⟩ := h
  obtain ⟨G,hG,hy,hj⟩ := rational_progression_scale (by omega) hcop he₁.symm
  have hg : 0<G := by by_contra! hn; rw [show G=0 by omega,zero_mul] at hG; omega
  have hall' : ∀ d ∈ ds, ∃ j ≤ e, strip p d = G*a^(e-j)*b^j := by
    intro d hd
    obtain ⟨j,hje,he⟩ := hall _ hd
    exact ⟨j,hje,hj j hje _ he⟩
  obtain ⟨g,u,s,hspan,hu,hs,hperm,hmap,hfirst⟩ := group_progression hb hba e G hg ds
    ⟨d₁,hm₁,hy⟩ hall'
  have hzero := hfirst _ hm₀ (he₀.trans hG)
  subst g
  exact ⟨G,u,s,hg,hu,hs,by simpa using hperm,by simpa using hmap⟩

theorem rankOne_of_inProgression {p : ℕ} {ds : List ℕ} (h : InProgression p ds) : RankOne p ds := by
  obtain ⟨a,b,x,e,hb,hba,hcop,hx,he⟩ := h
  obtain ⟨G,u,s,hg,hu,hs,hperm,hmap⟩ := blocksAt_of_positionsAt hb hba hcop ⟨x,e,hx,he⟩
  exact ⟨a,b,G,u,s,hb,hba,hcop,hg,hu,hs,hperm,hmap⟩

end ErdosStraus.Geometric

