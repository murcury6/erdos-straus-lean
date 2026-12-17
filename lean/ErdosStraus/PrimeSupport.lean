import ErdosStraus.GeometricPrimeBase
import ErdosStraus.PrimeSupportData
import Mathlib.Data.Nat.Factors

namespace ErdosStraus.Geometric

/-- If every prime in the stripped lcm equals q, all actual ratios have
    the form q^i, even when the indices are negative. -/
theorem ratiosAt_of_single_prime_support {p q : ℕ} {ds : List ℕ} (hq : q.Prime)
    (hne : ds≠[]) (hpos : ∀ d∈ds, 0<d)
    (hs : ∀ r : ℕ, r.Prime → r ∣ commonLCM p (commonScale p ds) ds → r=q) :
    RatiosAt p ds (q:ℚ) := by
  let G := commonScale p ds
  have hG (d : ℕ) (hd : d∈ds) : G∣strip p d := listGCD_dvd (List.mem_map_of_mem hd)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
  have hg : 0<G := by
    by_contra! hz
    have hv := hG x hx
    rw [show G=0 by omega,Nat.zero_dvd] at hv
    exact (strip_pos (p:=p) (hpos _ hx)).ne' hv
  have power (d : ℕ) (hd : d∈ds) : ∃ e : ℕ, reduced p G d=q^e := by
    have ht := Nat.div_pos (Nat.le_of_dvd (strip_pos (hpos d hd)) (hG d hd)) hg
    have hL : reduced p G d ∣ commonLCM p G ds := dvd_listLCM (List.mem_map_of_mem hd)
    exact ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (n:=reduced p G d) ht.ne'
      (fun hpr hdr => hs _ hpr (hdr.trans hL))⟩
  intro d hd f hf
  obtain ⟨i,hi⟩ := power d hd
  obtain ⟨j,hj⟩ := power f hf
  refine ⟨(i:ℤ)-j,?_⟩
  rw [← reduced_ratio_eq hg (hG d hd) (hG f hf),hi,hj,
    zpow_sub₀ (by exact_mod_cast hq.ne_zero : (q:ℚ)≠0)]
  push_cast; rfl

theorem no_prime_base_688716001 {q : ℕ} (hq : q.Prime) :
    ¬ FixedRatioEgyptian 5 688716001 4 (q:ℚ) :=
  fun h => no_prime_row_688716001 hq
    ((fixedPrime_quartet_iff prime_688716001 (by decide) hq).mp h).2

theorem two_ratio_primes_required_688716001 {ds : List ℕ} (ht : ds.length=4)
    (hpos : ∀d∈ds, 0<d) (he : (5:ℚ)/688716001=unitSum ds) :
    let L := commonLCM 688716001 (commonScale 688716001 ds) ds
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q≠r ∧ q∣L ∧ r∣L := by
  let L := commonLCM 688716001 (commonScale 688716001 ds) ds
  have hne : ds ≠ [] := by rintro rfl; simp at ht
  have other (q : ℕ) (hq : q.Prime) : ∃ r : ℕ, r.Prime ∧ r∣L ∧ r≠q := by
    by_contra! h
    exact no_prime_base_688716001 hq ⟨ds,ht,hpos,he,ratiosAt_of_single_prime_support hq hne hpos h⟩
  obtain ⟨q,hq,hd,_⟩ := other 2 Nat.prime_two
  obtain ⟨r,hr,hdr,hneq⟩ := other q hq
  exact ⟨q,r,hq,hr,hneq.symm,hd,hdr⟩

#print axioms two_ratio_primes_required_688716001
#print axioms support_34_attained_688716001

end ErdosStraus.Geometric
