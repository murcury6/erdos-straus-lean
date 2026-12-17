import ErdosStraus.GeometricIntegral

namespace ErdosStraus.Geometric

/-- Occupied exponents with each multiplicity written out. -/
private def exponents (u : Block) : Steps → List ℕ
  | [] => List.replicate u.size 0
  | (g,v)::s => List.replicate u.size 0 ++ (exponents v s).map (g+·)

private theorem expLength (u : Block) (s : Steps) : (exponents u s).length = u.size+count s := by
  induction s generalizing u with
  | nil => simp [exponents,count]
  | cons x s ih => rcases x with ⟨g,v⟩; simp [exponents,count,ih]

private theorem expLe (u : Block) (s : Steps) {j : ℕ} (hj : j ∈ exponents u s) : j ≤ span s := by
  induction s generalizing u j with
  | nil => simp [exponents] at hj; simp [span,hj]
  | cons x s ih =>
    rcases x with ⟨g,v⟩; simp only [exponents,List.mem_append,List.mem_map] at hj
    rcases hj with hj | ⟨i,hi,rfl⟩
    · have := List.eq_of_mem_replicate hj; omega
    · exact Nat.add_le_add_left (ih v hi) _

private theorem expZero (u : Block) (s : Steps) (hu : 0<u.size) : 0 ∈ exponents u s := by
  cases s with
  | nil => simpa [exponents] using hu.ne'
  | cons x s => rcases x with ⟨g,v⟩; simp [exponents,hu.ne']

private theorem expMax (u : Block) (s : Steps) (hu : 0<u.size) (hs : valid s) : span s ∈ exponents u s := by
  induction s generalizing u with
  | nil => exact expZero u [] hu
  | cons x s ih =>
    rcases x with ⟨g,v⟩; rcases hs with ⟨_,hv,hs⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih v hv hs,rfl⟩)

private theorem powSum_shift (q g : ℕ) (ds : List ℕ) :
    (ds.map (fun j => q^(g+j))).sum = q^g * (ds.map (q^·)).sum := by
  induction ds with
  | nil => simp
  | cons j ds ih => simp only [List.map_cons,List.sum_cons]; rw [ih,pow_add,Nat.mul_add]

private theorem powSum (q : ℕ) (u : Block) (s : Steps) :
    ((exponents u s).map (q^·)).sum = polynomial 1 q 1 u.size s := by
  induction s generalizing u with
  | nil => simp [exponents,polynomial]
  | cons x s ih =>
    rcases x with ⟨g,v⟩
    simp only [exponents,List.map_append,List.sum_append,List.map_replicate,pow_zero,
      List.sum_replicate, Nat.nsmul_eq_mul,Nat.mul_one,List.map_map,polynomial,one_pow]
    change _ + ((exponents v s).map (fun j => q^(g+j))).sum = _
    rw [powSum_shift,ih]; simp [Block.weight,Block.size]

private theorem poly_congr {m p : ℕ} (hp : Nat.ModEq m p 1) (q : ℕ)
    (u : Block) (s : Steps) : Nat.ModEq m (polynomial p q 1 (u.weight p) s) (polynomial 1 q 1 u.size s) := by
  have hw (v : Block) : Nat.ModEq m (v.weight p) v.size := by
    simpa [Block.weight,Block.size] using (hp.mul_right v.free).add_right v.marked
  induction s generalizing u with
  | nil => exact hw u
  | cons x s ih =>
    rcases x with ⟨g,v⟩
    simpa [polynomial, Block.weight,Block.size] using (hw u).add ((ih v).mul_left (q^g))

/-- Every four-entry integral shape has its two extremes and two intermediate
    exponents. Taking a modulus dividing both p-1 and 5q^e forgets the marks. -/
private theorem fourPowers {p q e : ℕ} (he : 0<e) (h : IntegralShape 5 p 4 q e) :
    ∃ i ≤ e, ∃ j ≤ e, ∀ M, Nat.ModEq M p 1 → M ∣ 5*q^e → M ∣ 1+q^i+q^j+q^e := by
  obtain ⟨u,s,hu,hs,ht,rfl,hd⟩ := h
  let ds := exponents u s
  have hz := expZero u s hu
  have hend := expMax u s hu hs
  have hle : ∀ {j : ℕ}, j ∈ ds → j ≤ span s := fun h => expLe u s h
  have hlen : ds.length=4 := (expLength u s).trans ht
  have hc (M : ℕ) (hp : Nat.ModEq M p 1) (hm : M ∣ 5*q^(span s)) : M ∣ (ds.map (q^·)).sum := by
    rw [show (ds.map (q^·)).sum = _ from powSum q u s]
    exact ((poly_congr hp q u s).dvd_iff (dvd_refl M)).mp (hm.trans hd)
  change 0∈ds at hz; change span s ∈ ds at hend
  change ∀ {j : ℕ}, j ∈ ds → j ≤ span s at hle
  clear_value ds
  rcases ds with _|⟨a,ds⟩ <;> try simp at hlen
  rcases ds with _|⟨b,ds⟩ <;> try simp at hlen
  rcases ds with _|⟨c,ds⟩ <;> try simp at hlen
  rcases ds with _|⟨d,ds⟩ <;> try simp at hlen
  rcases ds with _|⟨z,ds⟩ <;> try simp at hlen
  have ha := hle (j:=a) (by simp); have hb := hle (j:=b) (by simp)
  have hc' := hle (j:=c) (by simp); have hd' := hle (j:=d) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hend
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hc
  have pick (i j : ℕ) (hi : i≤span s) (hj : j≤span s)
      (hpoly : q^a+(q^b+(q^c+q^d)) = 1+q^i+q^j+q^(span s)) :
      ∃ i ≤ span s, ∃ j ≤ span s, ∀ M, Nat.ModEq M p 1 → M ∣ 5*q^(span s) → M ∣ 1+q^i+q^j+q^(span s) := by
    exact ⟨i,hi,j,hj,fun M h₁ h₂ => hpoly ▸ hc M h₁ h₂⟩
  rcases hz with h0|h0|h0|h0 <;> rcases hend with hEnd|hEnd|hEnd|hEnd
  · omega
  · exact pick c d hc' hd' (by simp only [←h0,←hEnd,pow_zero]; ac_rfl)
  · exact pick b d hb hd' (by simp only [←h0,←hEnd,pow_zero]; ac_rfl)
  · exact pick b c hb hc' (by simp only [←h0,←hEnd,pow_zero]; ac_rfl)
  · exact pick c d hc' hd' (by simp only [←h0,←hEnd,pow_zero]; ac_rfl)
  · omega
  · exact pick a d ha hd' (by simp only [←h0,←hEnd,pow_zero]; ac_rfl)
  · exact pick a c ha hc' (by simp only [←h0,←hEnd,pow_zero]; ac_rfl)
  · exact pick b d hb hd' (by simp only [←h0,←hEnd,pow_zero]; ac_rfl)
  · exact pick a d ha hd' (by simp only [←h0,←hEnd,pow_zero]; ac_rfl)
  · omega
  · exact pick a b ha hb (by simp only [←h0,←hEnd,pow_zero]; ac_rfl)
  · exact pick b c hb hc' (by simp only [←h0,←hEnd,pow_zero]; ac_rfl)
  · exact pick a c ha hc' (by simp only [←h0,←hEnd,pow_zero]; ac_rfl)
  · exact pick a b ha hb (by simp only [←h0,←hEnd,pow_zero]; ac_rfl)
  · omega
private theorem pow2mod (j : ℕ) : 2^j%16=0 ∨ 2^j%16=1 ∨ 2^j%16=2 ∨ 2^j%16=4 ∨ 2^j%16=8 := by
  by_cases h : 4≤j
  · exact Or.inl (Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 h))
  · push_neg at h; interval_cases j <;> decide

private theorem pow3mod (j : ℕ) : 3^j%9=0 ∨ 3^j%9=1 ∨ 3^j%9=3 := by
  by_cases h : 2≤j
  · exact Or.inl (Nat.mod_eq_zero_of_dvd (pow_dvd_pow 3 h))
  · push_neg at h; interval_cases j <;> decide

/-- Bases two through five cannot occur at any admissible p. -/
theorem smallIntegralBase_excluded {p q e : ℕ} (hp : p%720=1) (hq : 2≤q) (hq' : q≤5) :
    ¬ IntegralShape 5 p 4 q e := by
  intro h
  have hp' : Nat.ModEq 720 p 1 := hp
  have he : 0<e := by
    by_contra! hz
    obtain ⟨u,s,hu,hs,ht,hspan,hd⟩ := h
    cases s with
    | nil =>
      simp only [count,Nat.add_zero] at ht
      simp only [span] at hspan; subst e
      simp only [pow_zero,Nat.mul_one,polynomial] at hd
      have hm : Nat.ModEq 5 (u.weight p) u.size := by
        simpa [Block.weight,Block.size] using (((hp'.of_dvd (by decide : 5∣720)).mul_right u.free).add_right u.marked)
      rw [ht] at hm; change _%5=4%5 at hm; omega
    | cons x s => rcases x with ⟨g,v⟩; rcases hs with ⟨hg,_,_⟩; simp [span] at hspan; omega
  obtain ⟨i,hi,j,hj,H⟩ := fourPowers he h
  have short (h720 : 5*q^e ∣ 720) : False := by
    have hd := H _ (hp'.of_dvd h720) (dvd_refl _)
    have hle := Nat.le_of_dvd (by positivity : 0<1+q^i+q^j+q^e) hd
    have := Nat.pow_le_pow_right (by omega : 0<q) hi
    have := Nat.pow_le_pow_right (by omega : 0<q) hj
    have hpos : 0<q^e := by positivity
    omega
  have large (M : ℕ) (h₁ : M ∣ 720) (h₂ : M ∣ q^e) : M ∣ 1+q^i+q^j := by
    have hd := H _ (hp'.of_dvd h₁) (h₂.trans (dvd_mul_left _ _))
    exact (Nat.dvd_add_iff_left h₂).mpr hd
  interval_cases q
  · by_cases he4 : 4≤e
    · have := large 16 (by decide) (pow_dvd_pow 2 he4)
      have := pow2mod i; have := pow2mod j; omega
    · push_neg at he4; interval_cases e <;> exact short (by decide)
  · by_cases he2 : 2≤e
    · have := large 9 (by decide) (pow_dvd_pow 3 he2)
      have := pow3mod i; have := pow3mod j; omega
    · push_neg at he2; interval_cases e; exact short (by decide)
  · by_cases he2 : 2≤e
    · have hd := large 16 (by decide) (pow_dvd_pow 4 he2)
      have hi' := pow2mod (2*i); have hj' := pow2mod (2*j)
      rw [pow_mul] at hi' hj'; norm_num at hi' hj'
      omega
    · push_neg at he2; interval_cases e; exact short (by decide)
  · have hd := large 5 (by decide) (dvd_pow_self 5 he.ne')
    have hm (z : ℕ) : 5^z%5=0 ∨ 5^z%5=1 := by
      cases z with
      | zero => decide
      | succ z => exact Or.inl (Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega)))
    have := hm i; have := hm j; omega
end ErdosStraus.Geometric



