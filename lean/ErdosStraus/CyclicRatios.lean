import ErdosStraus.Progression

namespace ErdosStraus.Geometric

/-- Every stripped denominator ratio is an integral power of a prescribed
    base. This asks for inclusion in its cyclic subgroup, allowing gaps. -/
def RatiosAt (p : ℕ) (ds : List ℕ) (q : ℚ) : Prop :=
  ∀ d ∈ ds, ∀ f ∈ ds, ∃ z : ℤ, (strip p d : ℚ) / strip p f = q^z
/-- Multiplicative rank at most one: one positive rational generates
    every pairwise ratio of the stripped denominators, using ℤ exponents.
    Cancelling their common gcd has no effect on these ratios. -/
def CyclicRatios (p : ℕ) (ds : List ℕ) : Prop :=
  ∃ q : ℚ, 0 < q ∧ ∀ d ∈ ds, ∀ f ∈ ds, ∃ z : ℤ,
    (strip p d : ℚ) / strip p f = q^z

private theorem proper_fraction {q : ℚ} (hp : 0 < q) (hlt : q < 1) :
    ∃ a b : ℕ, 0 < b ∧ b < a ∧ a.Coprime b ∧ q = (b:ℚ)/a := by
  have hn := Rat.num_pos.mpr hp
  have he : (q.num.natAbs:ℚ) = q.num := by
    calc
      _ = ((q.num.natAbs : ℤ) : ℚ) := by simp
      _ = _ := congrArg (fun t : ℤ => (t:ℚ)) (Int.natAbs_of_nonneg hn.le)
  have hq : q = (q.num.natAbs:ℚ)/q.den := by rw [he,Rat.num_div_den]
  have hd : (0:ℚ)<q.den := by exact_mod_cast q.pos
  refine ⟨q.den,q.num.natAbs,by omega,?_,q.reduced.symm,hq⟩
  rw [hq,div_lt_one hd] at hlt
  exact_mod_cast hlt

private theorem orient {q : ℚ} (hp : 0 < q) :
    ∃ a b : ℕ, 0 < b ∧ b < a ∧ a.Coprime b ∧
      ∀ z : ℤ, ∃ w : ℤ, q^z = ((b:ℚ)/a)^w := by
  rcases lt_trichotomy q 1 with h | rfl | h
  · obtain ⟨a,b,hb,hba,hcop,he⟩ := proper_fraction hp h
    exact ⟨a,b,hb,hba,hcop,fun z => ⟨z,by rw [he]⟩⟩
  · exact ⟨2,1,by decide,by decide,by decide,fun z => ⟨0,by simp⟩⟩
  · obtain ⟨a,b,hb,hba,hcop,he⟩ := proper_fraction (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ h)
    exact ⟨a,b,hb,hba,hcop,fun z => ⟨-z,by simp [← he]⟩⟩

theorem positionsAt_of_ratiosAt {p a b : ℕ} {ds : List ℕ} (hne : ds ≠ [])
    (hpos : ∀ d ∈ ds, 0<d) (hb : 0<b) (hba : b<a)
    (h : RatiosAt p ds ((b:ℚ)/a)) : PositionsAt p ds a b := by
  classical
  let r : ℚ := (b:ℚ)/a
  have ha : 0 < a := by omega
  have hr : r ≠ 0 := by dsimp [r]; positivity
  obtain ⟨d₀,hd₀⟩ := List.exists_mem_of_ne_nil _ hne
  let v := strip p d₀
  have hv : (0:ℚ) < v := by exact_mod_cast strip_pos (p:=p) (hpos _ hd₀)
  have hex (d : ℕ) (hd : d ∈ ds) : ∃ z : ℤ, (strip p d:ℚ) / v = r^z := by
    exact h d hd d₀ hd₀
  let f := fun d => if hd : d ∈ ds then (hex d hd).choose else 0
  have hf (d : ℕ) (hd : d ∈ ds) : (strip p d:ℚ) = r^(f d)*v := by
    apply (div_eq_iff hv.ne').mp
    simpa [f,hd] using (hex d hd).choose_spec
  have hne' : ds.toFinset.Nonempty := ⟨d₀,List.mem_toFinset.mpr hd₀⟩
  obtain ⟨lo,hlo,hmin⟩ := ds.toFinset.exists_min_image f hne'
  obtain ⟨hi,hhi,hmax⟩ := ds.toFinset.exists_max_image f hne'
  let ix := fun d => (f d - f lo).toNat
  have idx (d : ℕ) (hd : d ∈ ds) : (ix d : ℤ) = f d - f lo :=
    Int.toNat_of_nonneg (by have := hmin d (List.mem_toFinset.mpr hd); omega)
  have hlo' := List.mem_toFinset.mp hlo
  have hhi' := List.mem_toFinset.mp hhi
  have cross (d : ℕ) (hd : d ∈ ds) : strip p d * a^(ix d) = strip p lo * b^(ix d) := by
    have he : (strip p d:ℚ) = strip p lo * r^(ix d) := by
      rw [hf d hd,hf lo hlo',← zpow_natCast,idx _ hd,zpow_sub₀ hr]
      field_simp
    dsimp [r] at he
    rw [div_pow] at he
    have hn : (a:ℚ)^(ix d) ≠ 0 := by positivity
    apply Nat.cast_inj (R:=ℚ) |>.mp
    push_cast
    calc
      _ = ((strip p lo:ℚ) * ((b:ℚ)^(ix d) / (a:ℚ)^(ix d))) * (a:ℚ)^(ix d) := by rw [← he]
      _ = _ := by field_simp
  refine ⟨strip p lo,ix hi,strip_pos (hpos _ hlo'),⟨lo,hlo',rfl⟩,
    ⟨hi,hhi',cross hi hhi'⟩,?_⟩
  intro d hd
  have hm := hmax d (List.mem_toFinset.mpr hd)
  exact ⟨ix d,by have := idx _ hd; have := idx _ hhi'; omega,cross d hd⟩

theorem inProgression_of_cyclicRatios {p : ℕ} {ds : List ℕ} (hne : ds ≠ [])
    (hpos : ∀ d ∈ ds, 0 < d) (h : CyclicRatios p ds) : InProgression p ds := by
  obtain ⟨q,hq,hpow⟩ := h
  obtain ⟨a,b,hb,hba,hcop,hor⟩ := orient hq
  have hh : RatiosAt p ds ((b:ℚ)/a) := by
    intro d hd f hf
    obtain ⟨z,hz⟩ := hpow d hd f hf
    obtain ⟨w,hw⟩ := hor z
    exact ⟨w,hz.trans hw⟩
  obtain ⟨x,e,hx,he⟩ := positionsAt_of_ratiosAt hne hpos hb hba hh
  exact ⟨a,b,x,e,hb,hba,hcop,hx,he⟩

end ErdosStraus.Geometric


