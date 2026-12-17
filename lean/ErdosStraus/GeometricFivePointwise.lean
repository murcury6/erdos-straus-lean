import ErdosStraus.GeometricFive
import ErdosStraus.GeometricRealization

namespace ErdosStraus.Geometric

/-- The three shifted cofactors in the pointwise theorem for numerator five. -/
def FiveCofactorTest (p : ℕ) : Prop := ∃ l : ℕ, l.Prime ∧ l%5≠1 ∧
  (l ∣ (p+1)/2 ∨ l ∣ (p+2)/3 ∨ l ∣ (2*p+1)/3)

/-- The residual quartic alternative with t = ((p+1)/2)/s. -/
def FiveQuarticTest (p : ℕ) : Prop := ∃ s t : ℕ, (p+1)/2=s*t ∧ s%8=7 ∧
  (8*s^3 ∣ t+1 ∨ 8*s^3 ∣ t+p)

/-- A quartet at a prime p = 1 modulo 720 with all ratios of stripped
    denominators powers of one positive rational exists exactly under
    the pointwise cofactor or quartic conditions. -/
theorem five_cyclic_iff {p : ℕ} (hp : p.Prime) (h720 : p%720=1) :
    CyclicEgyptian 5 p 4 ↔ FiveCofactorTest p ∨ FiveQuarticTest p := by
  obtain ⟨x,rfl⟩ : ∃ x : ℕ, p=720*x+1 := ⟨p/720,by omega⟩
  have h₁ : (720*x+1+1)/2=360*x+1 := by omega
  have h₂ : (720*x+1+2)/3=240*x+1 := by omega
  have h₃ : (2*(720*x+1)+1)/3=480*x+1 := by omega
  change CyclicEgyptian 5 _ 4 ↔ _
  have H : (FiveCofactorTest (720*x+1) ∨ FiveQuarticTest (720*x+1)) ↔
      FiveFactor x ∨ FiveQuartic x := by
    simp [FiveCofactorTest,FiveQuarticTest,FiveFactor,FiveQuartic,h₁,h₂,h₃]
  rw [H]
  constructor
  · rintro ⟨ds,hlen,hpos,heq,hcy⟩
    have hne : ds≠[] := by rintro rfl; simp at hlen
    have hp2 := hp.two_le
    have hr := rankOne_of_inProgression (inProgression_of_cyclicRatios hne hpos hcy)
    obtain ⟨a,b,e,hb,hba,hab,hap,hbp,hs⟩ := primitiveShape_of_rankOne hp (by omega) (by omega) hr heq
    rw [hlen] at hs
    exact five_shape_necessity hb hba hab hap hbp hs
  · intro h
    obtain ⟨a,b,e,hb,hba,hab,hap,hbp,hs⟩ := five_conditions_primitive hp h
    exact primitiveShape_to_cyclicEgyptian hp (by decide) hb hba hab hap hbp hs

/-- Under the stronger 1 mod 20 condition on the first cofactor every
    quartet requires at least two multiplicatively independent ratios. -/
theorem five_no_cyclic_of_residues {p : ℕ} (hp : p.Prime) (h720 : p%720=1)
    (hh : ∀ l : ℕ, l.Prime → l ∣ (p+1)/2 → l%20=1)
    (huv : ∀ l : ℕ, l.Prime → (l ∣ (p+2)/3 ∨ l ∣ (2*p+1)/3) → l%5=1) :
    ¬ CyclicEgyptian 5 p 4 := by
  intro h
  have H := (five_cyclic_iff hp h720).mp h
  obtain ⟨x,rfl⟩ : ∃ x : ℕ, p=720*x+1 := ⟨p/720,by omega⟩
  have h₁ : (720*x+1+1)/2=360*x+1 := by omega
  have h₂ : (720*x+1+2)/3=240*x+1 := by omega
  have h₃ : (2*(720*x+1)+1)/3=480*x+1 := by omega
  rw [h₁] at hh; rw [h₂,h₃] at huv
  apply five_conditions_excluded hh huv
  simpa [FiveCofactorTest,FiveQuarticTest,FiveFactor,FiveQuartic,h₁,h₂,h₃] using H

end ErdosStraus.Geometric
