import ErdosStraus.PrimeMultiplierFrontier

namespace ErdosStraus.PrimeMultiplierComplete

open PrimeMultiplierFrontier

/-- At a prime not dividing k, at least one denominator of every
three-term expansion is a multiple of p. -/
theorem denominator_divisible {k p x y z : ℕ} (hp : p.Prime) (reduced : ¬p∣k)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (eq : (k:ℚ)/p=1/x+1/y+1/z) : p∣x ∨ p∣y ∨ p∣z := by
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hx' : (x:ℚ) ≠ 0 := by positivity
  have hy' : (y:ℚ) ≠ 0 := by positivity
  have hz' : (z:ℚ) ≠ 0 := by positivity
  have cross : k*(x*(y*z))=p*(y*z+x*z+x*y) := by
    field_simp at eq
    exact_mod_cast (show (k:ℚ)*(x*(y*z))=p*(y*z+x*z+x*y) by linarith only [eq])
  have d : p∣k*(x*(y*z)) := ⟨_,cross⟩
  rcases hp.dvd_mul.mp ((hp.dvd_mul.mp d).resolve_left reduced) with h|h
  · exact Or.inl h
  · exact Or.inr (hp.dvd_mul.mp h)

/-- A divisor criterion for the original equation, valid even when
the gap kj-1 is larger than the prime or is divisible by it. -/
theorem egyptian_iff_divisor {k p : ℕ} (hk : 4≤k) (hp : p.Prime) (reduced : ¬p∣k) :
    Egyptian k p 3 ↔ ∃ j : ℕ, 0<j ∧ ∃ d : ℕ, d∣j^2 ∧
      (if p∣k*j-1 then (k*j-1)/p∣j+d else k*j-1∣p*j+d) := by
  have test (j : ℕ) (hj : 0<j) : AtMultiplier k p j ↔ ∃ d : ℕ, d∣j^2 ∧
      (if p∣k*j-1 then (k*j-1)/p∣j+d else k*j-1∣p*j+d) := by
    by_cases div : p∣k*j-1
    · simpa only [if_pos div] using divisible_gap_iff hk hp hj div
    · simpa only [if_neg div] using coprime_gap_iff hk hp hj (hp.coprime_iff_not_dvd.mpr div)
  refine ⟨?_,fun ⟨j,hj,h⟩ => atMultiplier_egyptian hp.pos hj ((test j hj).mpr h)⟩
  rintro ⟨ds,len,pos,eq⟩
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp len
  obtain ⟨hx,hy,hz⟩ : 0<x ∧ 0<y ∧ 0<z := by simpa using pos
  have e : (k:ℚ)/p=1/x+1/y+1/z := by simpa [add_assoc] using eq
  rcases denominator_divisible hp reduced hx hy hz e with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
  · have posj : 0<j := by by_contra! h; simp [show j=0 by omega] at hx
    exact ⟨j,posj,(test j posj).mp ⟨y,z,hy,hz,e⟩⟩
  · have posj : 0<j := by by_contra! h; simp [show j=0 by omega] at hy
    exact ⟨j,posj,(test j posj).mp ⟨x,z,hx,hz,by simpa only [add_comm,add_left_comm,add_assoc] using e⟩⟩
  · have posj : 0<j := by by_contra! h; simp [show j=0 by omega] at hz
    exact ⟨j,posj,(test j posj).mp ⟨x,y,hx,hy,by simpa only [add_comm,add_left_comm,add_assoc] using e⟩⟩

#print axioms denominator_divisible
#print axioms egyptian_iff_divisor

end ErdosStraus.PrimeMultiplierComplete
