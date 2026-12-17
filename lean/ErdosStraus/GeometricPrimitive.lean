import ErdosStraus.GeometricRational
import ErdosStraus.Progression

namespace ErdosStraus.Geometric

def lastBlock (u : Block) : Steps → Block
  | [] => u
  | (_,v)::s => lastBlock v s

theorem lastWeight (p : ℕ) (u : Block) (s : Steps) :
    finalWeight p (u.weight p) s = (lastBlock u s).weight p := by
  induction s generalizing u with
  | nil => rfl
  | cons x s ih => exact ih _

theorem lastSize (u : Block) (s : Steps) (hu : 0<u.size) (hs : valid s) :
    0<(lastBlock u s).size ∧ (lastBlock u s).size≤u.size+count s := by
  induction s generalizing u with
  | nil => simp [lastBlock,count,hu]
  | cons x s ih =>
    rcases x with ⟨g,v⟩; rcases hs with ⟨_,hv,hs⟩
    obtain ⟨hp,hl⟩ := ih v hv hs
    exact ⟨hp,by simp only [lastBlock,count]; omega⟩

private theorem free_block {p d : ℕ} (hp : 1<p) (hd : 0<d) (u : Block)
    (hc : (blockDenominators p d u).map (strip p) = blockDenominators 1 d u)
    (hpd : p ∣ d) : u.free=0 := by
  by_contra! hn
  have hEq : strip p d=d := by
    rcases u with ⟨f,m⟩; change f≠0 at hn; cases f with
    | zero => contradiction
    | succ j => simpa [blockDenominators,List.replicate_succ] using (List.cons.inj (by simpa only [blockDenominators,List.replicate_succ,List.cons_append,List.map_cons] using hc)).1
  rw [strip, if_pos hpd] at hEq
  have := Nat.div_lt_self hd hp; omega

private theorem freeEnds {p a b G : ℕ} (u : Block) (s : Steps) (hp : 1<p)
    (ha : 0<a) (hb : 0<b) (hG : 0<G)
    (hc : (denominators p a b G u s).map (strip p) = denominators 1 a b G u s) :
    (p ∣ G*a^(span s) → u.free=0) ∧ (p ∣ G*b^(span s) → (lastBlock u s).free=0) := by
  induction s generalizing G u with
  | nil =>
    simp only [denominators] at hc; have h := free_block hp hG u hc
    exact ⟨by simpa [span] using h,by simpa [span,lastBlock] using h⟩
  | cons x s ih =>
    rcases x with ⟨g,v⟩
    simp only [denominators,List.map_append] at hc
    have hsplit := List.append_inj hc (by simp [blockDenominators])
    exact ⟨free_block hp (by positivity) u hsplit.1,fun hh =>
      (ih v (by positivity) hsplit.2).2 (by simpa [span,pow_add,Nat.mul_assoc] using hh)⟩

/-- A geometric expansion whose marks come from stripping the original
    denominators admits a reduced ratio coprime to the target prime on both
    sides. A freely chosen partition need not have this property. -/
theorem primitiveShape_of_rankOne {p k : ℕ} {ds : List ℕ} (hp : p.Prime) (hp2 : 2<p)
    (ht : ds.length<p) (hr : RankOne p ds) (he : (k:ℚ)/p=unitSum ds) :
    ∃ a b e : ℕ, 0<b ∧ b<a ∧ a.Coprime b ∧ a.Coprime p ∧ b.Coprime p ∧
      ShapeAt k p ds.length a b e := by
  obtain ⟨a,b,G,u,s,hb,hba,hab,hG,hu,hs,hperm,hcan⟩ := hr
  have ha : 0<a := by omega
  have hc := freeEnds u s hp.one_lt ha hb hG hcan
  have hlen := hperm.length_eq.trans (denominators_length ..)
  have hsum := he.trans (unitSum_perm hperm)
  rw [denominators_sum hp.pos ha hb hG] at hsum
  have hcross := (div_eq_div_iff (by positivity : (p:ℚ)≠0) (by positivity)).mp hsum
  have hnat : k*(p*G*(a*b)^(span s)) = polynomial p a b (u.weight p) s*p := by exact_mod_cast hcross
  have hd : k*(a*b)^(span s) ∣ polynomial p a b (u.weight p) s := by
    refine ⟨G,?_⟩; apply Nat.eq_of_mul_eq_mul_right hp.pos; rw [← hnat]; ring
  cases s with
  | nil =>
    have hpodd := Nat.Prime.coprime_iff_not_dvd hp |>.mpr (show ¬p∣2 by intro h; have := Nat.le_of_dvd (by decide : 0<2) h; omega)
    refine ⟨2,1,0,by decide,by decide,by decide,hpodd.symm,by simp,u,[],hu,trivial,hlen.symm,rfl,?_⟩
    simpa [span,polynomial] using hd
  | cons entry rest =>
    rcases entry with ⟨g,v⟩
    rcases hs with ⟨hg,hv,hs⟩
    have hE : 0 < g+span rest := by omega
    have hA : a ∣ u.weight p * b^(g+span rest) + a^g * polynomial p a b (v.weight p) rest :=
      (dvd_mul_of_dvd_right (dvd_pow (dvd_mul_right a b) hE.ne') k).trans hd
    have dA : a ∣ u.weight p := (hab.pow_right _).dvd_of_dvd_mul_right
      ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_pow_self _ hg.ne') _)).mpr hA)
    have cap : a.Coprime p := by
      apply Nat.Coprime.symm; apply hp.coprime_iff_not_dvd.mpr; intro hpa
      have hf := hc.1 (dvd_mul_of_dvd_right (dvd_pow hpa hE.ne') _)
      have hdm : p ∣ u.marked := by simpa [Block.weight,hf] using hpa.trans dA
      have hm : 0<u.marked := by unfold Block.size at hu; omega
      have := Nat.le_of_dvd hm hdm
      unfold Block.size at hlen; omega
    have cbp : b.Coprime p := by
      apply Nat.Coprime.symm; apply hp.coprime_iff_not_dvd.mpr; intro hpb
      let w := lastBlock u ((g,v)::rest)
      have hfree : w.free=0 := hc.2 (dvd_mul_of_dvd_right (dvd_pow hpb hE.ne') _)
      have hlast := lastSize u ((g,v)::rest) hu ⟨hg,hv,hs⟩
      change 0<w.size ∧ w.size≤_ at hlast
      obtain ⟨z,hz⟩ := polynomial_end (p:=p) (a:=a) (b:=b) (c:=u.weight p) (s:=(g,v)::rest) ⟨hg,hv,hs⟩
      have hB := (dvd_mul_of_dvd_right (dvd_pow (dvd_mul_left b a) hE.ne') k).trans hd
      rw [hz,lastWeight] at hB
      have dw : b ∣ w.weight p := (hab.symm.pow_right _).dvd_of_dvd_mul_left
        ((Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr hB)
      have hm : p ∣ w.marked := by simpa [Block.weight,hfree] using hpb.trans dw
      unfold Block.size at hlast hlen
      have := Nat.le_of_dvd (show 0<w.marked by omega) hm; omega
    exact ⟨a,b,_,hb,hba,hab,cap,cbp,u,(g,v)::rest,hu,⟨hg,hv,hs⟩,hlen.symm,rfl,hd⟩

end ErdosStraus.Geometric


