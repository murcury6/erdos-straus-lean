import ErdosStraus.SubsetProductFibers
import ErdosStraus.RatioClusterGeometry
import ErdosStraus.SecondConstruction

namespace ErdosStraus.AdjacentGapNine

open Finset BinomialShift

private def nontrivial (a : ZMod 9) : Prop := a.val ∈ [2,4,5,7,8]

private instance (a : ZMod 9) : Decidable (nontrivial a) := by
  unfold nontrivial
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem residue_witness : ∀ a b c d : ZMod 9,
    nontrivial a → nontrivial b → nontrivial c → nontrivial d →
    ∃ v ∈ ([2,a,b,c,d] : List (ZMod 9)).sublists', v.prod = -1 := by
  decide +kernel

/-- Four distinct nonidentity prime factors in the odd cofactor suffice to
produce a squarefree divisor of twice that cofactor equal to minus one mod 9. -/
theorem squarefree_seed_of_four {m : ℕ} (hm : m%18=1)
    (hfour : 4 ≤ (m.primeFactors.filter fun q => q%9≠1).card) :
    ∃ D : ℕ, Squarefree D ∧ D∣2*m ∧ 9∣D+1 := by
  classical
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq hfour
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he⟩ := card_eq_four.mp hc
  let L : List ℕ := [2,a,b,c,d]
  have data {q : ℕ} (hq : q∈s) : q.Prime ∧ q∣m ∧ q≠2 ∧ nontrivial (q:ZMod 9) := by
    obtain ⟨hq',hneq⟩ := mem_filter.mp (hs hq)
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq'
    have h2 : q≠2 := fun h => by subst q; omega
    have h3 : ¬3∣q := fun h => by have := h.trans hd; omega
    refine ⟨hp,hd,h2,?_⟩
    simp only [nontrivial,ZMod.val_natCast,List.mem_cons,List.not_mem_nil,or_false]
    omega
  have ha := data (q:=a) (by simp [he])
  have hb := data (q:=b) (by simp [he])
  have hc' := data (q:=c) (by simp [he])
  have hd := data (q:=d) (by simp [he])
  have hl : L.Nodup := by
    simp [L,Ne.symm ha.2.2.1,Ne.symm hb.2.2.1,Ne.symm hc'.2.2.1,Ne.symm hd.2.2.1,
      hab,hac,had,hbc,hbd,hcd]
  obtain ⟨v,hv,hprod⟩ := residue_witness _ _ _ _ ha.2.2.2 hb.2.2.2 hc'.2.2.2 hd.2.2.2
  have hsub : v.Sublist (L.map (fun q : ℕ => (q:ZMod 9))) := List.mem_sublists'.mp hv
  obtain ⟨V,hV,rfl⟩ := List.sublist_map_iff.mp hsub
  have hpos : 2*m ≠ 0 := by omega
  have primes {q : ℕ} (h : q∈V.toFinset) : q∈(2*m).primeFactors := by
    have hin := hV.subset (List.mem_toFinset.mp h)
    rcases List.mem_cons.mp hin with rfl | hin
    · exact Nat.mem_primeFactors.mpr ⟨by decide,dvd_mul_right 2 _,hpos⟩
    · have hq : q∈s := by simpa [he] using hin
      exact Nat.mem_primeFactors.mpr ⟨(data hq).1,dvd_mul_of_dvd_right (data hq).2.1 2,hpos⟩
  let D := V.toFinset.prod id
  have hsq : Squarefree D := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hne => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors (primes hp)) (Nat.prime_of_mem_primeFactors (primes hq))).mpr hne))
    (fun q h => (Nat.prime_of_mem_primeFactors (primes h)).squarefree)
  refine ⟨D,hsq,(prod_dvd_prod_of_subset V.toFinset (2*m).primeFactors id (fun _ h => primes h)).trans
    (Nat.prod_primeFactors_dvd _),?_⟩
  apply (ZMod.natCast_eq_zero_iff ..).mp
  have hD : (D:ZMod 9) = -1 := by
    dsimp [D]
    rw [Nat.cast_prod,List.prod_toFinset _ (hl.sublist hV)]
    exact hprod
  push_cast
  simp [hD]

/-- At the second possible denominator for the class 1 modulo 180, four
exceptional prime residues guarantee a fixed fraction of all squarefree
divisors as distinct strict completion ratios. -/
theorem second_denominator_many_ratios {p : ℕ} (hp : p%180=1) (hlarge : 9<p)
    (hfour : 4 ≤ (((p+9)/10).primeFactors.filter fun q => q%9≠1).card) :
    HasExactRatioCluster 5 p 9 ((2:ℝ)^(((p+9)/5).primeFactors.card+1)/64) := by
  let m := (p+9)/10
  let T := (p+9)/5
  have hm : m%18=1 := by dsimp [m]; omega
  have hT : 0<T := by dsimp [T]; omega
  have he : 5*T=p+9 := by dsimp [T]; omega
  have htm : 2*m=T := by dsimp [m,T]; omega
  obtain ⟨D,hsq,hd,h9⟩ := squarefree_seed_of_four hm hfour
  rw [htm] at hd
  have sdiff : T.primeFactors \ (9:ℕ).primeFactors=T.primeFactors := by
    apply sdiff_eq_left.mpr
    apply disjoint_left.mpr
    intro q hq hq9
    have hpq := Nat.prime_of_mem_primeFactors hq9
    have hq3 : q=3 := (Nat.prime_dvd_prime_iff_eq hpq (by decide : Nat.Prime 3)).mp
      (hpq.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq9 : q∣3^2))
    subst q
    have h3 := Nat.dvd_of_mem_primeFactors hq
    dsimp [T] at h3
    omega
  have h := exact_gap_fixed_fraction_of_seed (by decide : 0<9) hlarge hT he hsq hd h9
  rw [sdiff] at h
  norm_num [show Nat.totient 9=6 by decide] at h
  exact h

/-- The threshold four is sharp even at a prime input in the claimed progression. -/
theorem three_factors_need_not_give_squarefree_seed :
    Nat.Prime 248041 ∧ 248041%180=1 ∧
    (((248041+9)/10 : ℕ).primeFactors.filter fun q => q%9≠1).card=3 ∧
    ¬∃ D : ℕ, Squarefree D ∧ D∣(248041+9)/5 ∧ 9∣D+1 := by
  have h5 : Nat.Prime 5 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h41 : Nat.Prime 41 := by norm_num
  refine ⟨by norm_num,by decide,?_,?_⟩
  · rw [show (248041+9)/10=11^2*5*41 by decide,
      Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow 11 (by decide), h11.primeFactors,h5.primeFactors,h41.primeFactors]
    decide
  · rintro ⟨D,hsq,hd,hn⟩
    have hdiv : D∣4510 := (hsq.dvd_pow_iff_dvd (by decide : 2≠0)).mp
      (hd.trans (by decide : (248041+9)/5 ∣ 4510^2))
    obtain ⟨E,he⟩ := hdiv
    have hd9 : D%9=8 := by omega
    have he9 : E%9=8 := by
      have hh : 4510%9=(D*E)%9 := congrArg (·%9) he
      rw [Nat.mul_mod,hd9] at hh
      omega
    have small : D≤67 ∨ E≤67 := by
      by_contra! h
      have := Nat.mul_le_mul h.1 h.2
      omega
    have no : ∀ j : Fin 68, ¬(j.val∣4510 ∧ j.val%9=8) := by decide
    rcases small with h|h
    · exact no ⟨D,by omega⟩ ⟨⟨E,he⟩,hd9⟩
    · exact no ⟨E,by omega⟩ ⟨⟨D,by simpa [mul_comm] using he⟩,he9⟩

set_option maxRecDepth 12000 in
/-- The density factor 1/32 is attained at a prime for which the first
denominator fails. Exactly one of the 32 squarefree divisors of the next
denominator is a completion ratio. -/
theorem fraction_is_sharp_after_first_failure :
    Nat.Prime 366841 ∧
    (¬∃ ds : List ℕ, ds.length=2 ∧ (∀ u∈ds, 0<u) ∧
      (5:ℚ)/366841 = unitSum (73369::ds)) ∧
    (73370:ℕ).primeFactors.card=5 ∧ minusDivisors 73370 9={638} ∧
    ∀ d : ℕ, 1<d → d∣73370 →
      ((∃ y : ℕ, StrictRepresentation 5 366841 (73370,y,d*y)) ↔ d=638) := by
  classical
  have hp : Nat.Prime 366841 := by norm_num
  have hT : Nat.Prime 73369 := by norm_num
  have hm : (36685:ℕ).primeFactors={5,11,23,29} := by
    rw [show 36685=5*11*23*29 by decide,
      Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      (by norm_num : Nat.Prime 29).primeFactors,(by norm_num : Nat.Prime 23).primeFactors,
      (by norm_num : Nat.Prime 11).primeFactors,(by norm_num : Nat.Prime 5).primeFactors]
    decide
  have only (d : ℕ) (hdiv : d∣73370) (h9 : 9∣d+1) : d=638 := by
    obtain ⟨e,he⟩ := hdiv
    have hd9 : d%9=8 := by omega
    have he9 : e%9=7 := by
      have hh : 73370%9=(d*e)%9 := congrArg (·%9) he
      rw [Nat.mul_mod,hd9] at hh
      omega
    have small : d≤270 ∨ e≤270 := by
      by_contra! h
      have := Nat.mul_le_mul h.1 h.2
      omega
    rcases small with h|h
    · have none : ∀ j : Fin 271, ¬(j.val∣73370 ∧ j.val%9=8) := by decide
      exact (none ⟨d,by omega⟩ ⟨⟨e,he⟩,hd9⟩).elim
    · have check : ∀ j : Fin 271, j.val∣73370 → j.val%9=7 → j.val=115 := by decide
      have he' := check ⟨e,by omega⟩ ⟨d,by simpa [mul_comm] using he⟩ he9
      change e=115 at he'
      rw [he'] at he
      omega
  have four : 4 ≤ ((36685:ℕ).primeFactors.filter fun q => q%9≠1).card := by rw [hm]; decide
  obtain ⟨D,hD,hd,h9⟩ := squarefree_seed_of_four (by decide : 36685%18=1) four
  obtain rfl := only D hd h9
  refine ⟨hp,?_,?_,?_,?_⟩
  · intro rep
    obtain ⟨q,hq,hdiv,hr⟩ := (three_with_first_shift_iff hp (by decide)
      (by decide : 5*73369=366841+4)).mp (by simpa only [Nat.cast_ofNat] using rep)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hT).mp hdiv
    omega
  · rw [show 73370=2*36685 by decide,Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors,hm]
    decide
  · ext d
    simp only [minusDivisors,mem_filter,Nat.mem_divisors,mem_singleton]
    exact ⟨fun h => only d h.1.1 h.2.2,fun h => h ▸ ⟨⟨hd,by decide⟩,hD,h9⟩⟩
  · intro d hd' hdiv
    constructor
    · rintro ⟨y,hy⟩
      have he := (ratio_cluster_size_identity (by decide : 0<366841)
        (by decide : 5*73370=366841+9) hd' hy).1
      have hprod : 9∣366841*73370*(d+1) := ⟨y*d,by rw [←he]; ring⟩
      exact only d hdiv ((by decide : Nat.Coprime 9 (366841*73370)).dvd_of_dvd_mul_left hprod)
    · rintro rfl
      obtain ⟨y,z,hy,rfl⟩ := complete_shift_ordered (by decide : 9<366841)
        (by decide : 0<73370) (by decide : 1<638) (by decide : 5*73370=366841+9) h9 hd
      exact ⟨y,hy⟩

#print axioms squarefree_seed_of_four
#print axioms second_denominator_many_ratios
#print axioms three_factors_need_not_give_squarefree_seed
#print axioms fraction_is_sharp_after_first_failure

end ErdosStraus.AdjacentGapNine
