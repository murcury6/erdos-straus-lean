import ErdosStraus.GeometricCriteria
import ErdosStraus.RatioDual

namespace ErdosStraus.Geometric

theorem prime_688716001 : Nat.Prime 688716001 := by norm_num

private theorem prime_factor_mem {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hp : ∀ f ∈ fs, Nat.Prime f) (hd : q∣fs.prod) : q∈fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    rcases hq.dvd_mul.mp hd with h|h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hp _ List.mem_cons_self)).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun f hf => hp _ (List.mem_cons_of_mem _ hf)) h)

theorem no_prime_row_688716001 {q : ℕ} (hq : q.Prime) : ¬IntegralBaseRow 688716001 q := by
  intro h
  have hd : q∣688716001+1 ∨ q∣688716001+2 ∨ q∣2*688716001+1 := by
    have h₁ := dvd_pow_self q (by decide : 2≠0)
    have h₃ := dvd_pow_self q (by decide : 3≠0)
    have h₄ := dvd_pow_self q (by decide : 4≠0)
    rcases h with h|h|h|h|h
    · exact Or.inl h.2
    · exact Or.inl (h₁.trans h.2)
    · rcases h.2 with h|h
      · exact Or.inl ((Nat.dvd_add_iff_left (dvd_refl q)).mpr (h₄.trans h))
      · exact Or.inl ((Nat.dvd_add_iff_left (dvd_mul_left _ _)).mpr (h₄.trans h))
    · exact Or.inr h.2
    · rcases h.2 with h|h; exact Or.inr (Or.inl (h₃.trans h)); exact Or.inr (Or.inr (h₃.trans h))
  have small : q∈([2,13,17,23,37,1831,3,331,693571,459144001] : List ℕ) := by
    rcases hd with h|h|h
    · have hm := prime_factor_mem hq [2,13,17,23,37,1831]
        (by simp; norm_num) (by exact h)
      simp at hm ⊢; tauto
    · have hm := prime_factor_mem hq [3,331,693571]
        (by simp; norm_num) (by exact h)
      simp at hm ⊢; tauto
    · have hm := prime_factor_mem hq [3,459144001]
        (by simp; norm_num) (by exact h)
      simp at hm ⊢; tauto
  simp only [List.mem_cons,List.not_mem_nil,or_false] at small
  rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    revert h <;> unfold IntegralBaseRow <;> decide

/-- The explicit quartet has primitive stripped lcm 34 = 2·17. -/
theorem support_34_attained_688716001 :
    ∃ ds : List ℕ, ds.length=4 ∧ (∀ d∈ds, 0<d) ∧
      (5:ℚ)/688716001=unitSum ds ∧ commonLCM 688716001 (commonScale 688716001 ds) ds=34 := by
  let ds : List ℕ := [141794471,4821012014,97656121031030471,3320308115055036014]
  refine ⟨ds,rfl,by decide,?_,by decide⟩
  norm_num [ds,unitSum_cons]

end ErdosStraus.Geometric
