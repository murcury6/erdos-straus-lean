import ErdosStraus.BinaryCompletionCount

namespace ErdosStraus

/-- Counting each positive binary expansion once by placing its smaller denominator first. -/
noncomputable def unorderedBinaryCount (c N : ℕ) : ℕ :=
  Nat.card {p : BinaryCompletions c N // p.val.1 ≤ p.val.2}

private def swapCompletions (c N : ℕ) : BinaryCompletions c N ≃ BinaryCompletions c N :=
  Function.Involutive.toPerm (fun p => ⟨(p.val.2,p.val.1),p.prop.2.1,p.prop.1,
    p.prop.2.2.trans (add_comm _ _)⟩) (by rintro ⟨⟨y,z⟩,_⟩; rfl)

private theorem diagonal_denominator {c N : ℕ} (hN : 0 < N) (p : BinaryCompletions c N)
    (he : p.val.1 = p.val.2) : c*p.val.1 = 2*N := by
  obtain ⟨⟨y,z⟩,hy,hz,h⟩ := p
  change y = z at he
  subst z
  change (c:ℚ)/N = 1/(y:ℚ)+1/y at h
  rw [← add_div,show (1:ℚ)+1=2 by norm_num] at h
  have heq := (div_eq_div_iff (by positivity : (N:ℚ) ≠ 0) (by positivity : (y:ℚ) ≠ 0)).mp h
  exact_mod_cast heq

private theorem diagonal_iff {c N : ℕ} (hN : 0 < N) (hcop : N.Coprime c) :
    (∃ p : BinaryCompletions c N, p.val.1 = p.val.2) ↔ c ∣ 2 := by
  constructor
  · rintro ⟨p,hp⟩
    exact hcop.symm.dvd_of_dvd_mul_right ⟨_,(diagonal_denominator hN p hp).symm⟩
  · rintro ⟨w,hw⟩
    have hwpos : 0 < w := by by_contra! hz; simp [show w=0 by omega] at hw
    have hy : 0 < w*N := Nat.mul_pos hwpos hN
    refine ⟨⟨(w*N,w*N),hy,hy,?_⟩,rfl⟩
    change (c:ℚ)/N = 1/(↑(w*N):ℚ)+1/(↑(w*N):ℚ)
    rw [← add_div,show (1:ℚ)+1=2 by norm_num]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    exact_mod_cast (show c*(w*N)=2*N by rw [← Nat.mul_assoc,← hw])

/-- A nondiagonal unordered pair gives two orders. A diagonal pair exists precisely
when the reduced numerator divides two, in which case it is unique. -/
theorem twice_unorderedBinaryCount {c N : ℕ} (hc : 0 < c) (hN : 0 < N)
    (hcop : N.Coprime c) : 2 * unorderedBinaryCount c N = Nat.card (BinaryCompletions c N) +
      (if c ∣ 2 then 1 else 0) := by
  classical
  letI := Fintype.ofEquiv (binaryCompletionDivisors c N) (binaryCompletionEquiv hc hN hcop).symm
  let U := Finset.univ.filter (fun p : BinaryCompletions c N => p.val.1 ≤ p.val.2)
  let V := Finset.univ.filter (fun p : BinaryCompletions c N => p.val.2 ≤ p.val.1)
  let E := Finset.univ.filter (fun p : BinaryCompletions c N => p.val.1 = p.val.2)
  have hUV : U.card = V.card := Finset.card_equiv (swapCompletions c N) (by
    intro p; simp [U,V,swapCompletions])
  have hu : U ∪ V = Finset.univ := by
    ext p; simp [U,V,le_total]
  have he : U ∩ V = E := by
    ext p; simp [U,V,E,le_antisymm_iff]
  have hE : E.card = if c ∣ 2 then 1 else 0 := by
    split_ifs with hd
    · obtain ⟨p,hp⟩ := (diagonal_iff hN hcop).mpr hd
      apply Finset.card_eq_one.mpr
      refine ⟨p,?_⟩
      ext u
      simp only [E,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · intro hu
        have hy := Nat.eq_of_mul_eq_mul_left hc
          ((diagonal_denominator hN u hu).trans (diagonal_denominator hN p hp).symm)
        exact Subtype.ext (Prod.ext hy (hu.symm.trans (hy.trans hp)))
      · rintro rfl; exact hp
    · apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hd ((diagonal_iff hN hcop).mp ⟨p,(Finset.mem_filter.mp hp).2⟩)
  have hsum := Finset.card_union_add_card_inter U V
  rw [hu,he,hE,← hUV] at hsum
  have hcount : unorderedBinaryCount c N = U.card := by
    rw [unorderedBinaryCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [hcount,Nat.card_eq_fintype_card]
  simpa [two_mul,Finset.card_univ] using hsum.symm

#print axioms twice_unorderedBinaryCount

end ErdosStraus
