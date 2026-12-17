import ErdosStraus.LogarithmicSieve
import ErdosStraus.LogarithmicProgressions

namespace ErdosStraus.BinomialShift

open Filter Finset
open ErdosStraus.SieveCutoff

/-- A single first denominator close to n/k has many completions with
different squarefree integral ratios of the last two denominators. -/
def HasRatioCluster (k n B : ℕ) (t : ℝ) : Prop :=
  ∃ T : ℕ, n<k*T ∧ k*T≤n+B ∧ ∃ D : Finset ℕ, t≤(D.card:ℝ) ∧
    ∀ d∈D, 1<d ∧ Squarefree d ∧ d∣T ∧ ∃ y : ℕ, StrictRepresentation k n (T,y,d*y)

/-- All completions share the first denominator determined by k*T = n+s. -/
def HasExactRatioCluster (k n s : ℕ) (t : ℝ) : Prop :=
  ∃ T : ℕ, 0<s ∧ k*T=n+s ∧ ∃ D : Finset ℕ, t≤(D.card:ℝ) ∧
    ∀ d∈D, 1<d ∧ Squarefree d ∧ d∣T ∧ ∃ y : ℕ, StrictRepresentation k n (T,y,d*y)

theorem HasExactRatioCluster.mono {k n s : ℕ} {t u : ℝ} (h : HasExactRatioCluster k n s t)
    (ht : u≤t) : HasExactRatioCluster k n s u := by
  obtain ⟨T,hs,he,D,hD,hd⟩ := h
  exact ⟨T,hs,he,D,ht.trans hD,hd⟩

theorem HasExactRatioCluster.bounded {k n s B : ℕ} {t : ℝ} (h : HasExactRatioCluster k n s t)
    (hsB : s≤B) : HasRatioCluster k n B t := by
  obtain ⟨T,hs,he,D,hD,hd⟩ := h
  exact ⟨T,by omega,by omega,D,hD,hd⟩

theorem HasRatioCluster.mono {k n B V : ℕ} {t u : ℝ} (h : HasRatioCluster k n B t)
    (hb : B≤V) (ht : u≤t) : HasRatioCluster k n V u := by
  obtain ⟨T,hlo,hhi,D,hD,hd⟩ := h
  exact ⟨T,hlo,hhi.trans (Nat.add_le_add_left hb _),D,ht.trans hD,hd⟩

/-- Distinct positive final ratios distinguish the underlying triples. -/
theorem HasRatioCluster.strict {k n B : ℕ} {t : ℝ} (h : HasRatioCluster k n B t) :
    ∃ W : Finset (ℕ × ℕ × ℕ), t≤(W.card:ℝ) ∧ ∀ r∈W, StrictRepresentation k n r := by
  classical
  obtain ⟨T,_,_,D,hD,hd⟩ := h
  choose y hy using fun d : D => (hd d d.property).2.2.2
  let F (d : D) := (T,y d,d.val*y d)
  have hf : Function.Injective F := by
    intro d e he
    obtain ⟨hey,hez⟩ : y d=y e ∧ d.val*y d=e.val*y e := by simpa [F] using he
    rw [hey] at hez
    have hpos : 0<y e := (hy e).1.trans (hy e).2.1
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_right hpos hez)
  refine ⟨Finset.univ.map ⟨F,hf⟩,by simpa using hD,?_⟩
  intro r hr
  obtain ⟨d,_,rfl⟩ := mem_map.mp hr
  exact hy d

/-- A uniform bound for the first-denominator gap and a power of log X
different squarefree ratios outside the indicated exceptional set. -/
def LogRatioRich (k : ℕ) (f : ℕ → ℕ) (H : ℝ) : Prop :=
  ∃ B : ℕ, LogAbundance (fun j => HasRatioCluster k (f j) B) H

theorem LogRatioRich.strict {k : ℕ} {f : ℕ → ℕ} {H : ℝ} (h : LogRatioRich k f H) :
    LogRich k f H := by
  obtain ⟨B,hb⟩ := h
  exact hb.mono (g:=fun j t => ∃ W : Finset (ℕ × ℕ × ℕ), t≤(W.card:ℝ) ∧
    ∀ r∈W, StrictRepresentation k (f j) r) (fun _ _ h => h.strict)

theorem logRatioRich_of_tail {k J : ℕ} {f : ℕ → ℕ} {H : ℝ}
    (h : LogRatioRich k (fun j => f (J+j)) H) : LogRatioRich k f H := by
  obtain ⟨B,h⟩ := h
  exact ⟨B,logAbundance_of_tail (J:=J) h⟩

theorem logRatioRich_of_residue_classes {k : ℕ} {f : ℕ → ℕ} {H : ℝ} (m : ℕ) (hm : 0<m)
    (h : ∀ i : Fin m, LogRatioRich k (fun j => f (i.val+m*j)) H) : LogRatioRich k f H := by
  classical
  choose B hB using h
  refine ⟨univ.sup B,logAbundance_of_residue_classes m hm (fun _ _ _ ht h => h.mono le_rfl ht) ?_⟩
  intro i
  exact (hB i).mono (fun _ _ h => h.mono (le_sup (f:=B) (mem_univ i)) le_rfl)

/-- The odd prime subsets for a single good shift give different ratios,
all dividing the same first denominator. -/
theorem exact_ratio_cluster_of_shift_hits (B : Finset ℕ) (k n Z L : ℕ)
    (hk : 0<k) (hn : 0<n) (hi : ∀ h∈B, h<n ∧ k∣n+h)
    (hcount : B.card*L < ∑ h∈B,(shiftPrimeHits k n h Z).card) :
    ∃ h∈B, HasExactRatioCluster k n h ((2:ℝ)^L) := by
  classical
  obtain ⟨h,hB,hL⟩ := SieveHitBounds.some_shift_has_many_hits B _ L hcount
  let S := shiftPrimeHits k n h Z
  have hcard : L<S.card := hL
  have hnon : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨hsmall,hdiv⟩ := hi h hB
  let T := (n+h)/k
  have hT : 0<T := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hk
  have he : k*T=n+h := Nat.mul_div_cancel' hdiv
  have primes (q : ℕ) (hq : q∈S) : q.Prime ∧ h∣q+1 ∧ q∣T := by
    obtain ⟨hp,hkq,hc,hdq⟩ := (mem_filter.mp hq).2
    rw [← he] at hdq
    exact ⟨hp,hc,(hp.dvd_mul.mp hdq).resolve_left hkq⟩
  have hpos : 0<h := by
    obtain ⟨q,hq⟩ := hnon
    have hh := (primes q hq).2.1
    by_contra! hz
    rw [show h=0 by omega] at hh
    simp at hh
  let W := S.powerset.filter fun s => Odd s.card
  let prod (s : Finset ℕ) := ∏ p∈s,p
  have hprime (s : Finset ℕ) (hs : s∈W) (p : ℕ) (hp : p∈s) :=
    primes p (mem_powerset.mp (mem_filter.mp hs).1 hp)
  have recover (s : Finset ℕ) (hs : s∈W) : (prod s).primeFactors=s :=
    Nat.primeFactors_prod (fun p hp => (hprime s hs p hp).1)
  have hD : (W.image prod).card = W.card := card_image_of_injOn
    (fun i hi j hj he => (recover i hi).symm.trans ((congrArg Nat.primeFactors he).trans (recover j hj)))
  have hpow := Nat.pow_le_pow_right (by decide : 0<2) hcard
  rw [pow_succ,← twice_odd_subset_count hnon] at hpow
  have hsize : 2^L≤W.card := by dsimp only [W]; omega
  refine ⟨h,hB,T,hpos,he,
    W.image prod,by rw [hD]; exact_mod_cast hsize,?_⟩
  intro d hd
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
  obtain ⟨hq,hc,hd⟩ := odd_product_witness s (mem_filter.mp hs).2 (hprime s hs)
  have hsquare : Squarefree (prod s) := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hne => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hprime s hs p hp).1 (hprime s hs q hq).1).mpr hne))
    (fun p hp => (hprime s hs p hp).1.squarefree)
  obtain ⟨y,z,hr,heq⟩ := complete_shift_ordered hsmall hT hq he hc hd
  exact ⟨hq,hsquare,hd,y,heq.symm ▸ hr⟩

theorem ratio_cluster_of_shift_hits (B : Finset ℕ) (k n Z L : ℕ)
    (hk : 0<k) (hn : 0<n) (hi : ∀ h∈B, h<n ∧ k∣n+h)
    (hcount : B.card*L < ∑ h∈B,(shiftPrimeHits k n h Z).card) :
    HasRatioCluster k n (B.sup id) ((2:ℝ)^L) := by
  obtain ⟨h,hB,hc⟩ := exact_ratio_cluster_of_shift_hits B k n Z L hk hn hi hcount
  exact hc.bounded (le_sup (f:=id) hB)

theorem logRatioRich_of_lower_mass {k : ℕ} {f : ℕ → ℕ} (hk : 0<k)
    (hf : ∀ j, 0<f j) (S : ShiftMarkSystem k f) {H w : ℝ} (hH : 0<H) (hw : 0<w)
    (hmass : ∀ᶠ Z : ℕ in atTop, 2*(H+w)*logLog Z ≤ S.mass Z) :
    LogRatioRich k f H := by
  let B := S.shifts.sup id
  obtain ⟨e,he,h⟩ := logarithmic_exception_of_shift_hits S (fun j => HasRatioCluster k (f j) B)
    (fun _ _ _ ht h => h.mono le_rfl ht) hH hw hmass (fun j Z L hh =>
      ratio_cluster_of_shift_hits S.shifts k (f j) Z L hk (hf j) (S.shift j) hh)
  exact ⟨B,e,he,3,by norm_num,h⟩

#print axioms ratio_cluster_of_shift_hits
#print axioms logRatioRich_of_lower_mass

end ErdosStraus.BinomialShift
