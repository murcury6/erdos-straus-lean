import ErdosStraus.PolynomialSieveCertificate

namespace ErdosStraus.FiniteSieve

open Finset
/-- The Chinese remainder theorem supplies all local intersection estimates.
The parameter θ allows the sieve to approach the full avoidance product. -/
theorem weighted_residue_moment (s : Finset ℕ) (R : ℕ → Finset ℕ)
    (X m : ℕ) (θ : ℝ) (hθ : θ∈Set.Icc (0:ℝ) 1) (hp : ∀ q∈s, q.Prime)
    (hR : ∀ q∈s, R q ⊆ range q) :
    let v := ∑ q∈s, θ*((R q).card/(q:ℝ))
    (∑ j∈range X, (1-θ)^((s.filter fun q => j%q∈R q).card)) ≤
      X*(Real.exp (-v)+v^(2*m+1)/(2*m+1).factorial) +
      (1+∑ q∈s, θ*((R q).card:ℝ))^(2*m) := by
  classical
  intro v
  let hits (j : ℕ) := s.filter fun q => j%q∈R q
  let p (q : ℕ) := (R q).card/(q:ℝ)
  let err (t : Finset ℕ) : ℝ := ∏ q∈t, ((R q).card:ℝ)
  have hpI (q : ℕ) (hq : q∈s) : p q∈Set.Icc (0:ℝ) 1 := by
    have hc := (card_le_card (hR q hq)).trans_eq (card_range q)
    exact ⟨by dsimp [p]; positivity,
      (div_le_one (by exact_mod_cast (hp q hq).pos)).mpr (by exact_mod_cast hc)⟩
  have h := weighted_hit_sieve_from_intersections θ hθ (range X) s hits p err m hpI (by
    intro t ht _
    have hind (j : ℕ) : t⊆hits j ↔ ∀ q∈t, j%q∈R q :=
      ⟨fun h q hq => (mem_filter.mp (h hq)).2,fun h q hq => mem_filter.mpr ⟨ht hq,h q hq⟩⟩
    simpa only [hind,card_range,p,err] using
      ErdosStraus.PolynomialResidueCount.residue_intersection_error t R X
        (fun q hq => hp q (ht hq)) (fun q hq => hR q (ht hq)))
  have hf (j : ℕ) : (s.filter fun q => q∈hits j)=hits j := by ext q; simp [hits]
  simp only [hf,card_range] at h
  exact h.trans (add_le_add_left (weighted_total_intersection_error θ hθ.1 s
    (fun q => ((R q).card:ℝ)) err (2*m) (by intros; positivity) (by intros; rfl)) _)

#print axioms weighted_residue_moment

end ErdosStraus.FiniteSieve
