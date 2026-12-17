import ErdosStraus.CyclicRatios

namespace ErdosStraus.Geometric

def CyclicEgyptian (k p t : ℕ) : Prop :=
  ∃ ds : List ℕ, ds.length=t ∧ (∀ d ∈ ds, 0<d) ∧ (k:ℚ)/p=unitSum ds ∧ CyclicRatios p ds

def FixedRatioEgyptian (k p t : ℕ) (q : ℚ) : Prop :=
  ∃ ds : List ℕ, ds.length=t ∧ (∀ d ∈ ds, 0<d) ∧ (k:ℚ)/p=unitSum ds ∧ RatiosAt p ds q
private theorem divides_denominator (p a b G : ℕ) (u : Block) (s : Steps) :
    ∀ d ∈ denominators p a b G u s, G ∣ d := by
  have hblock (G n : ℕ) (w : Block) {d : ℕ} (hd : d ∈ blockDenominators p (G*n) w) : G ∣ d := by
    rcases List.mem_append.mp hd with h|h
    · rw [List.eq_of_mem_replicate h]; exact dvd_mul_right _ _
    · rw [List.eq_of_mem_replicate h]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  induction s generalizing G u with
  | nil => intro d hd; apply hblock G 1 u; simpa [denominators] using hd
  | cons x s ih =>
    rcases x with ⟨g,v⟩
    intro d hd
    rcases List.mem_append.mp hd with hd|hd
    · exact hblock G _ _ hd
    · exact (dvd_mul_right G (b^g)).trans (ih _ v d hd)

private theorem sum_bound {p : ℕ} (hp : 0<p) {ds : List ℕ} (hd : ∀ d ∈ ds, p≤d) :
    unitSum ds ≤ (ds.length:ℚ)/p := by
  induction ds with
  | nil => simp
  | cons x ds ih =>
    have hx : p≤x := hd _ List.mem_cons_self
    have hxp : (0:ℚ)<p := by exact_mod_cast hp
    have hle : (1:ℚ)/x ≤ 1/p := one_div_le_one_div_of_le hxp (by exact_mod_cast hx)
    have ht := ih fun d hm => hd d (List.mem_cons_of_mem _ hm)
    simp only [unitSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_div]
    linarith

private theorem strip_shape {p a b : ℕ} (hp : p.Prime) (hap : a.Coprime p) (hbp : b.Coprime p)
    (G : ℕ) (hG : G.Coprime p) (u : Block) (s : Steps) :
    (denominators p a b G u s).map (strip p) = denominators 1 a b G u s := by
  have block (v : ℕ) (hv : v.Coprime p) (w : Block) :
      (blockDenominators p v w).map (strip p) = blockDenominators 1 v w := by
    have hf := hp.coprime_iff_not_dvd.mp hv.symm
    simp [blockDenominators,strip,hf,Nat.mul_div_cancel_left _ hp.pos]
  induction s generalizing G u with
  | nil => exact block G hG u
  | cons x s ih =>
    rcases x with ⟨g,v⟩
    simp only [denominators,List.map_append]
    rw [block _ (hG.mul_left (hap.pow_left _)), ih _ (hG.mul_left (hbp.pow_left _))]

private theorem primitive_value (a b G : ℕ) (u : Block) (s : Steps) :
    ∀ x ∈ denominators 1 a b G u s, ∃ j ≤ span s, x = G*a^(span s-j)*b^j := by
  have val {d z : ℕ} (w : Block) (h : z ∈ blockDenominators 1 d w) : z=d := by
    rcases List.mem_append.mp h with h|h
    · exact List.eq_of_mem_replicate h
    · simpa using List.eq_of_mem_replicate h
  induction s generalizing G u with
  | nil =>
    intro x hx
    exact ⟨0,by simp [span],by simpa [span] using val u hx⟩
  | cons y s ih =>
    rcases y with ⟨g,v⟩
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact ⟨0,Nat.zero_le _,by simpa [span] using val u hx⟩
    · obtain ⟨j,hj,he⟩ := ih _ v x hx
      refine ⟨g+j,by simp [span,hj],?_⟩
      simp only [span,Nat.add_sub_add_left, pow_add,he]; ring

theorem ratiosAt_of_blocksAt {p a b : ℕ} {ds : List ℕ} (hb : 0<b) (hba : b<a)
    (h : BlocksAt p ds a b) : RatiosAt p ds ((b:ℚ)/a) := by
  obtain ⟨G,u,s,hG,_,_,hperm,hstrip⟩ := h
  let q := (b:ℚ)/a
  have ha : 0<a := by omega
  have hq : 0<q := by dsimp [q]; positivity
  have rel (d : ℕ) (hd : d∈ds) : ∃ j : ℤ, (strip p d:ℚ) = (G:ℚ)*a^(span s)*q^j := by
    have hmem := List.mem_map_of_mem (f:=strip p) (hperm.mem_iff.mp hd)
    rw [hstrip] at hmem
    obtain ⟨j,hj,he⟩ := primitive_value a b G u s _ hmem
    refine ⟨j,?_⟩
    rw [he,zpow_natCast]; dsimp [q]; push_cast
    rw [div_pow,show (a:ℚ)^(span s) = (a:ℚ)^(span s-j)*a^j from (by rw [← pow_add, Nat.sub_add_cancel hj])]
    field_simp
  intro d hd f hf
  obtain ⟨i,hi⟩ := rel d hd
  obtain ⟨j,hj⟩ := rel f hf
  exact ⟨i-j,by rw [hi,hj,zpow_sub₀ hq.ne']; field_simp⟩

theorem cyclicRatios_of_rankOne {p : ℕ} {ds : List ℕ} (h : RankOne p ds) : CyclicRatios p ds := by
  obtain ⟨a,b,G,u,s,hb,hba,_,hu,hs,hv,hperm,hstrip⟩ := h
  have ha : 0<a := by omega
  exact ⟨(b:ℚ)/a,by positivity,ratiosAt_of_blocksAt hb hba ⟨G,u,s,hu,hs,hv,hperm,hstrip⟩⟩

theorem primitiveShape_to_fixedRatioEgyptian {k p t a b e : ℕ} (hp : p.Prime) (htk : t<k)
    (hb : 0<b) (hba : b<a) (hap : a.Coprime p) (hbp : b.Coprime p)
    (h : ShapeAt k p t a b e) : FixedRatioEgyptian k p t ((b:ℚ)/a) := by
  obtain ⟨u,s,hu,hs,hlen,rfl,G,he⟩ := h
  have ha : 0<a := by omega
  have hw : 0<u.weight p := by
    unfold Block.weight; unfold Block.size at hu; have hpos := hp.pos
    by_cases hz : u.free=0
    · simp_all
    · have := Nat.mul_pos hpos (by omega : 0<u.free); omega
  have hpoly : 0<polynomial p a b (u.weight p) s := by
    cases s with
    | nil => exact hw
    | cons x s => rcases x with ⟨g,w⟩; simp only [polynomial]; positivity
  have hG : 0<G := by by_contra! hz; rw [show G=0 by omega,mul_zero] at he; omega
  let ds := denominators p a b G u s
  have hdlen : ds.length=t := (denominators_length ..).trans hlen
  have hpos := denominators_positive hp.pos ha hb hG u s
  have hfrac : (k:ℚ)/p=unitSum ds := by
    dsimp [ds]; rw [denominators_sum hp.pos ha hb hG,he]; push_cast; field_simp
  have hGp : G.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hpg
    have bound : ∀ d ∈ ds, p≤d := fun d hd =>
      Nat.le_of_dvd (hpos d hd) (hpg.trans (divides_denominator p a b G u s d hd))
    have hle := sum_bound hp.pos bound
    rw [← hfrac,hdlen] at hle
    have ht : (k:ℚ) ≤ t := (div_le_div_iff_of_pos_right (by exact_mod_cast hp.pos)).mp hle
    exact (not_le.mpr htk) (by exact_mod_cast ht)
  exact ⟨ds,hdlen,hpos,hfrac,ratiosAt_of_blocksAt hb hba
    ⟨G,u,s,hG,hu,hs,.rfl,strip_shape hp hap hbp G hGp u s⟩⟩

theorem primitiveShape_to_cyclicEgyptian {k p t a b e : ℕ} (hp : p.Prime) (htk : t<k)
    (hb : 0<b) (hba : b<a) (_hab : a.Coprime b) (hap : a.Coprime p) (hbp : b.Coprime p)
    (h : ShapeAt k p t a b e) : CyclicEgyptian k p t := by
  obtain ⟨ds,hl,hpos,he,hq⟩ := primitiveShape_to_fixedRatioEgyptian hp htk hb hba hap hbp h
  have ha : 0<a := by omega
  exact ⟨ds,hl,hpos,he,(b:ℚ)/a,by positivity,hq⟩

end ErdosStraus.Geometric


