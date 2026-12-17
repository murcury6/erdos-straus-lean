import ErdosStraus.AsymmetricPaths
import ErdosStraus.RatioEscape

namespace ErdosStraus

/-- Every exact expansion of k/p of length t has a pair whose stripped
ratio, in lowest terms, has denominator strictly greater than H. -/
def RequiresLargeRatio (k p t H : ℕ) : Prop :=
  ∀ ds : List ℕ, ds.length = t → (∀ d ∈ ds, 0 < d) → (k:ℚ)/p = unitSum ds →
    ∃ d ∈ ds, ∃ e ∈ ds, H < ((strip p e : ℚ) / strip p d).den

theorem requiresLargeRatio_of_congruence {k p t H : ℕ} (hp : 0 < p)
    (ht : 0 < t) (htk : t < k) (hc : p ≡ 1 [MOD k*H.factorial]) :
    RequiresLargeRatio k p t H := by
  intro ds hlen hpos he
  apply stripped_ratio_den_gt hp hc _ (hlen.trans_lt htk) hpos he
  rintro rfl
  simp at hlen
  omega

/-- For every progression p = 1 mod M and every height bound H, there
are arbitrarily large primes where both expansions exist but every
expansion at either length exceeds the prescribed ratio denominator. -/
theorem unbounded_ratio_den_on_solvable_primes (M H N : ℕ) (hM : 0<M) :
    ∃ p > N, p.Prime ∧ M ∣ p-1 ∧ Egyptian 5 p 4 ∧ Egyptian 6 p 5 ∧
      RequiresLargeRatio 5 p 4 H ∧ RequiresLargeRatio 6 p 5 H := by
  let C := 30*H.factorial*M
  have hC : 0<C := by dsimp [C]; positivity
  obtain ⟨p,hp,hpr,hmod,L,s,t,_,_,h5,h6⟩ := arbitrarily_large_asymmetric_path_primes C N hC
  have hc : p ≡ 1 [MOD C] := ((Nat.modEq_iff_dvd' (by have := hpr.pos; omega)).mpr hmod).symm
  have hd5 : 5*H.factorial ∣ C := ⟨6*M, by dsimp [C]; ring⟩
  have hd6 : 6*H.factorial ∣ C := ⟨5*M, by dsimp [C]; ring⟩
  have hdM : M ∣ C := dvd_mul_left _ _
  exact ⟨p,hp,hpr,hdM.trans hmod,h5,h6,
    requiresLargeRatio_of_congruence hpr.pos (by decide) (by decide) (hc.of_dvd hd5),
    requiresLargeRatio_of_congruence hpr.pos (by decide) (by decide) (hc.of_dvd hd6)⟩

end ErdosStraus
