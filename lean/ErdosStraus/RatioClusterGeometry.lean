import ErdosStraus.QuantitativeBinomial
import ErdosStraus.LogarithmicPrimeProgressions

namespace ErdosStraus.BinomialShift

open Filter Finset

/-- A single cluster at a common numerator gives the same ratio set at
every positive divisor, with unchanged first-denominator gap. -/
theorem HasRatioCluster.of_dvd_numerator {K k n B : ℕ} {t : ℝ} (hK : 0<K)
    (hdiv : k∣K) (h : HasRatioCluster K n B t) : HasRatioCluster k n B t := by
  obtain ⟨s,rfl⟩ := hdiv
  have hs := Nat.pos_of_mul_pos_left hK
  obtain ⟨T,hl,hu,D,hD,hd⟩ := h
  refine ⟨s*T,by simpa [Nat.mul_assoc] using hl,by simpa [Nat.mul_assoc] using hu,D,hD,?_⟩
  intro d hmem
  obtain ⟨h₁,h₂,h₃,y,hr⟩ := hd d hmem
  refine ⟨h₁,h₂,h₃.trans (dvd_mul_left ..),s*y,?_⟩
  change StrictRepresentation k n (s*T,s*y,d*(s*y))
  rw [show d*(s*y)=s*(d*y) by ring]
  obtain ⟨hT,hTy,hyz,hw⟩ := hr
  refine ⟨Nat.mul_pos hs hT,Nat.mul_lt_mul_of_pos_left hTy hs,Nat.mul_lt_mul_of_pos_left hyz hs,?_⟩
  change (k:ℚ)/n = unitSum ([T,y,d*y].map (s*·))
  rw [unitSum_scale,←hw,Nat.cast_mul]
  have hsq : (s:ℚ)≠0 := Nat.cast_ne_zero.mpr hs.ne'
  field_simp

/-- The small signed gap in the first term controls the size of the
middle denominator. In fact its relative excess over nT/c is exactly 1/d. -/
theorem ratio_cluster_size_identity {k n c T y d : ℕ} (hn : 0<n)
    (hg : k*T=n+c) (hd : 1<d) (h : StrictRepresentation k n (T,y,d*y)) :
    c*y*d = n*T*(d+1) ∧ n*T<c*y ∧ 2*(c*y)≤3*(n*T) := by
  obtain ⟨hT,hTy,_,hw⟩ := h
  have hy : 0<y := hT.trans hTy
  have hdp : 0<d := by omega
  have hnq : (n:ℚ)≠0 := by positivity
  have hTq : (T:ℚ)≠0 := by positivity
  have hyq : (y:ℚ)≠0 := by positivity
  have hdq : (d:ℚ)≠0 := by positivity
  change (k:ℚ)/n = unitSum [T,y,d*y] at hw
  simp only [unitSum_cons,unitSum_nil,add_zero,Nat.cast_mul] at hw
  field_simp at hw
  have he : k*T*(y*d)=n*(d*y)+n*T*(d+1) := by
    exact_mod_cast (show (k:ℚ)*T*(y*d)=n*(d*y)+n*T*(d+1) by linarith only [hw])
  rw [hg] at he
  have hi : c*y*d=n*T*(d+1) := by nlinarith only [he]
  have hnT : 0<n*T := Nat.mul_pos hn hT
  have hlt : n*T*d<c*y*d := by
    rw [hi,Nat.mul_add,Nat.mul_one]
    exact Nat.lt_add_of_pos_right hnT
  have hle : 2*(c*y)*d≤3*(n*T)*d := by
    rw [Nat.mul_assoc,hi]
    nlinarith only [Nat.mul_le_mul_left (n*T) hd]
  exact ⟨hi,Nat.lt_of_mul_lt_mul_right hlt,Nat.le_of_mul_le_mul_right hle hdp⟩

/-- Removing all small ratios costs at most one completion per possible
integer ratio, while preserving every other feature of the cluster. -/
theorem large_ratios_in_cluster {k n B L : ℕ} (h : HasRatioCluster k n B (2*(L:ℝ))) :
    ∃ T : ℕ, n<k*T ∧ k*T≤n+B ∧ ∃ D : Finset ℕ, L≤D.card ∧ ∀ d∈D,
      L≤d ∧ 1<d ∧ Squarefree d ∧ d∣T ∧ ∃ y : ℕ, StrictRepresentation k n (T,y,d*y) := by
  classical
  obtain ⟨T,hl,hu,D,hD,hd⟩ := h
  let V := D.filter fun d => L≤d
  have hlow : (D.filter fun d => ¬L≤d).card≤L := by
    apply le_trans _ (card_range L).le
    apply card_le_card
    intro d hd
    exact mem_range.mpr (by have := (mem_filter.mp hd).2; omega)
  have he := D.filter_card_add_filter_neg_card_eq_card (fun d => L≤d)
  have hD' : 2*L≤D.card := by exact_mod_cast hD
  refine ⟨T,hl,hu,V,by dsimp [V]; omega,?_⟩
  intro d h
  exact ⟨(mem_filter.mp h).2,hd d (mem_filter.mp h).1⟩

/-- Arbitrarily large primes in each reduced class simultaneously have
clusters at all numerators through N, with uniform gap and exponent. -/
theorem prime_ratio_clusters (N : ℕ) :
    ∃ B : ℕ, ∃ ε : ℝ, 0<ε ∧ ∀ Q a A : ℕ, 0<Q → a<Q → a.Coprime Q →
      ∃ p : ℕ, p.Prime ∧ A<p ∧ p%Q=a ∧ ∀ k, 0<k → k≤N →
        HasRatioCluster k p B ((Real.log p)^ε) := by
  have h : LogRatioRich N.factorial id 2 := by
    apply logRatioRich_of_tail (J:=1)
    simpa [add_comm] using signed_binomial_logRatioRich N.factorial 1 1 0 1 1
      (Nat.factorial_pos _) (by decide) (by decide) (by decide) (by decide) 2 (by norm_num)
  obtain ⟨B,hB⟩ := h
  obtain ⟨e,he,hpr⟩ := logAbundance_large_primes (fun _ _ _ ht h => h.mono le_rfl ht) hB
  refine ⟨B,e,he,?_⟩
  intro Q a A hQ ha hco
  obtain ⟨p,hp,hbig,hres,h⟩ := hpr Q a A hQ ha hco
  exact ⟨p,hp,hbig,hres,fun k hk hkN => h.of_dvd_numerator (Nat.factorial_pos N) (Nat.dvd_factorial hk hkN)⟩

#print axioms prime_ratio_clusters
#print axioms ratio_cluster_size_identity
#print axioms large_ratios_in_cluster

end ErdosStraus.BinomialShift
