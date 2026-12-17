import ErdosStraus.SplitPrimeFirstDenominator
import Mathlib.Combinatorics.Pigeonhole

namespace ErdosStraus.BinomialShift

open Finset

private theorem exists_neutral_block {s : ℕ} (hs : 0<s) (S : Finset ℕ)
    (hunit : ∀ p∈S, p.Coprime s) (hcount : s*s.totient ≤ S.card) :
    ∃ V⊆S, V.card=s.totient ∧ (∏ p∈V,(p:ZMod s))=1 := by
  classical
  have hφ := Nat.totient_pos.mpr hs
  obtain ⟨r,_,hr⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s:=S) (t:=range s) (f:=fun p => p%s)
    (fun p _ => mem_range.mpr (Nat.mod_lt p hs)) (nonempty_range_iff.mpr hs.ne')
    (by simpa using hcount)
  obtain ⟨V,hV,hcard⟩ := exists_subset_card_eq hr
  have sub : V⊆S := hV.trans (filter_subset ..)
  obtain ⟨q,hq⟩ := card_pos.mp (hcard ▸ hφ : 0<V.card)
  have hres {p : ℕ} (hp : p∈V) : (p:ZMod s)=(q:ZMod s) :=
    (ZMod.natCast_eq_natCast_iff ..).mpr ((mem_filter.mp (hV hp)).2.trans (mem_filter.mp (hV hq)).2.symm)
  refine ⟨V,sub,hcard,?_⟩
  calc
    _ = ∏ _p∈V,(q:ZMod s) := prod_congr rfl fun _ hp => hres hp
    _ = (q:ZMod s)^s.totient := by rw [prod_const,hcard]
    _ = 1 := by simpa using (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.pow_totient (hunit q (sub hq)))

/-- From blocks of primes with product one modulo the gap one can
independently select or omit each block, keeping the same residue. -/
theorem many_neutral_subsets (s L : ℕ) (hs : 0<s) (S : Finset ℕ)
    (hunit : ∀ p∈S, p.Coprime s) (hcount : s*s.totient*L ≤ S.card) :
    ∃ W : Finset (Finset ℕ), 2^L≤W.card ∧ ∀ U∈W, U⊆S ∧ (∏ p∈U,(p:ZMod s))=1 := by
  classical
  induction L generalizing S with
  | zero => exact ⟨{∅},by simp,by simp⟩
  | succ L ih =>
    have hφ := Nat.totient_pos.mpr hs
    have hbound : s.totient≤s*s.totient := Nat.le_mul_of_pos_left _ hs
    rw [Nat.mul_succ] at hcount
    obtain ⟨V,hV,hcard,hneutral⟩ := exists_neutral_block hs S hunit (by omega)
    let R := S \ V
    have hR : R.card+V.card=S.card := card_sdiff_add_card_eq_card hV
    obtain ⟨W,hw,hW⟩ := ih R (fun p hp => hunit p (mem_sdiff.mp hp).1) (by omega)
    obtain ⟨v,hv⟩ := card_pos.mp (hcard ▸ hφ : 0<V.card)
    have dis (U : Finset ℕ) (hU : U∈W) : Disjoint U V := disjoint_left.mpr
      fun _ hp => (mem_sdiff.mp ((hW U hU).1 hp)).2
    let J := W.image (fun U => U ∪ V)
    have recover (U : Finset ℕ) (hU : U∈W) : (U∪V)\V=U := by
      ext p
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_right h.2,fun hp => ⟨Or.inl hp,disjoint_left.mp (dis U hU) hp⟩⟩
    have count : J.card=W.card := card_image_of_injOn (fun U hu V' hv' he =>
      (recover U hu).symm.trans ((congrArg (fun X : Finset ℕ => X\V) he).trans (recover V' hv')))
    have disj : Disjoint W J := disjoint_left.mpr (by
      intro U hU hJ
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hJ
      exact disjoint_left.mp (dis _ hU) (mem_union_right _ hv) hv)
    refine ⟨W∪J,by rw [card_union_of_disjoint disj,count,pow_succ]; omega,?_⟩
    intro U hU
    rcases mem_union.mp hU with h | h
    · exact ⟨(hW U h).1.trans sdiff_subset,(hW U h).2⟩
    · obtain ⟨A,hA,rfl⟩ := mem_image.mp h
      exact ⟨union_subset ((hW A hA).1.trans sdiff_subset) hV,
        by rw [prod_union (dis A hA),(hW A hA).2,hneutral,one_mul]⟩

/-- The seed may vary with the input. Only the number of prime divisors
it consumes enters the estimate when applying the pointwise construction. -/
theorem seed_cluster_from_primes {k n s T D L : ℕ} (hs : 0<s) (hn : s<n) (hT : 0<T)
    (heq : k*T=n+s) (hD : 1<D) (hsq : Squarefree D) (hd : D∣T) (hminus : s∣D+1)
    (hcard : s*s.totient*L ≤ (T.primeFactors \ (s.primeFactors ∪ D.primeFactors)).card) :
    HasExactRatioCluster k n s ((2:ℝ)^L) := by
  classical
  let S := T.primeFactors \ (s.primeFactors ∪ D.primeFactors)
  have prop {p : ℕ} (hp : p∈S) : p.Prime ∧ p∣T ∧ p.Coprime s ∧ p.Coprime D := by
    obtain ⟨hp,hno⟩ := mem_sdiff.mp hp
    have prime := Nat.prime_of_mem_primeFactors hp
    refine ⟨prime,Nat.dvd_of_mem_primeFactors hp,prime.coprime_iff_not_dvd.mpr ?_,prime.coprime_iff_not_dvd.mpr ?_⟩
    · exact fun hdv => hno (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨prime,hdv,hs.ne'⟩))
    · exact fun hdv => hno (mem_union_right _ (Nat.mem_primeFactors.mpr ⟨prime,hdv,by omega⟩))
  obtain ⟨W,hW,hw⟩ := many_neutral_subsets s L hs S (fun _ hp => (prop hp).2.2.1) hcard
  let f (U : Finset ℕ) := D * ∏ p∈U,p
  have prim {U : Finset ℕ} (hU : U∈W) {p : ℕ} (hp : p∈U) := prop ((hw U hU).1 hp)
  have recover {U : Finset ℕ} (hU : U∈W) :
      (∏ p∈U,p).primeFactors = U := Nat.primeFactors_prod (fun _ hp => (prim hU hp).1)
  have hsize : (W.image f).card=W.card := card_image_of_injOn (by
    intro U hU V hV he
    have eq := Nat.eq_of_mul_eq_mul_left (by omega : 0<D) he
    exact (recover hU).symm.trans ((congrArg Nat.primeFactors eq).trans (recover hV)))
  refine ⟨T,hs,heq,W.image f,by rw [hsize]; exact_mod_cast hW,?_⟩
  intro d hmem
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hmem
  let u := ∏ p∈U,p
  have hupos : 0<u := prod_pos fun _ hp => (prim hU hp).1.pos
  have hdu : D.Coprime u := Nat.coprime_prod_right_iff.mpr (fun p hp => (prim hU hp).2.2.2.symm)
  have huT : u∣T := (Finset.prod_dvd_prod_of_subset _ _ _ ((hw U hU).1.trans sdiff_subset)).trans
    (Nat.prod_primeFactors_dvd T)
  have divT := hdu.mul_dvd_of_dvd_of_dvd hd huT
  have sq : Squarefree u := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hne => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (prim hU hp).1 (prim hU hq).1).mpr hne))
    (fun p hp => (prim hU hp).1.squarefree)
  have hu : (u:ZMod s)=1 := by simpa [u] using (hw U hU).2
  have hcon : s∣D*u+1 := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    push_cast
    rw [hu,mul_one]
    simpa using (ZMod.natCast_eq_zero_iff ..).mpr hminus
  have hlarge := hD.trans_le (Nat.le_mul_of_pos_right D hupos)
  obtain ⟨y,z,hr,hz⟩ := complete_shift_ordered hn hT hlarge heq hcon divT
  exact ⟨hlarge,(Nat.squarefree_mul hdu).mpr ⟨hsq,sq⟩,divT,y,hz.symm ▸ hr⟩

/-- Removing neutral blocks bounds the cost of obtaining a seed without
assuming anything about the original seed's number of prime factors. -/
theorem small_squarefree_seed {s D : ℕ} (hs : 0<s) (hD : 1<D)
    (hsq : Squarefree D) (hminus : s∣D+1) :
    ∃ E : ℕ, E∣D ∧ 1<E ∧ Squarefree E ∧ s∣E+1 ∧ E.primeFactors.card≤s*s.totient := by
  classical
  induction D using Nat.strong_induction_on with
  | h D ih =>
    by_cases hc : D.primeFactors.card≤s*s.totient
    · exact ⟨D,dvd_refl _,hD,hsq,hminus,hc⟩
    have hunit : D.Coprime s := (show D.Coprime (D+1) by simp).coprime_dvd_right hminus
    obtain ⟨V,hV,hcount,hone⟩ := exists_neutral_block hs D.primeFactors
      (fun p hp => hunit.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)) (by omega)
    let R := D.primeFactors \ V
    let E := ∏ p∈R,p
    let F := ∏ p∈V,p
    have hcard : R.card+V.card=D.primeFactors.card := card_sdiff_add_card_eq_card hV
    have hφ := Nat.totient_pos.mpr hs
    have bound : s.totient≤s*s.totient := Nat.le_mul_of_pos_left _ hs
    have gt_one (S : Finset ℕ) (hS : S⊆D.primeFactors) (hn : 0<S.card) : 1<∏ p∈S,p := by
      obtain ⟨p,hp⟩ := card_pos.mp hn
      exact (Nat.prime_of_mem_primeFactors (hS hp)).one_lt.trans_le (Nat.le_of_dvd
        (prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (hS hq)).pos) (dvd_prod_of_mem _ hp))
    have hE : 1<E := gt_one R sdiff_subset (by omega)
    have hF : 1<F := gt_one V hV (by omega)
    have hEF : E*F=D := by dsimp [E,F,R]; rw [prod_sdiff hV,Nat.prod_primeFactors_of_squarefree hsq]
    have hdiv : E∣D := ⟨F,hEF.symm⟩
    have hlt : E<D := by rw [←hEF]; simpa using Nat.mul_lt_mul_of_pos_left hF (show 0<E by omega)
    have honeF : (F:ZMod s)=1 := by simpa [F] using hone
    have ecast : (D:ZMod s)=(E:ZMod s) := by rw [←hEF,Nat.cast_mul,honeF,mul_one]
    have hminusE : s∣E+1 := by
      apply (ZMod.natCast_eq_zero_iff ..).mp
      rw [Nat.cast_add,←ecast,←Nat.cast_add]
      exact (ZMod.natCast_eq_zero_iff ..).mpr hminus
    obtain ⟨U,hU,h1,h2,h3,h4⟩ := ih E hlt hE (hsq.squarefree_of_dvd hdiv) hminusE
    exact ⟨U,hU.trans hdiv,h1,h2,h3,h4⟩

#print axioms small_squarefree_seed

/-- A single seed yields an explicit exponential lower bound in the
number of different prime divisors of the prescribed first denominator. -/
theorem exact_gap_multiplicity_of_seed {k n s T D : ℕ} (hs : 0<s) (hn : s<n) (hT : 0<T)
    (heq : k*T=n+s) (hD : 1<D) (hsq : Squarefree D) (hd : D∣T) (hminus : s∣D+1) :
    let m := s*s.totient
    HasExactRatioCluster k n s
      ((2:ℝ)^((T.primeFactors.card-s.primeFactors.card-m)/m)) := by
  intro m
  obtain ⟨E,hE,hlarge,hsquare,hcon,hcard⟩ := small_squarefree_seed hs hD hsq hminus
  apply seed_cluster_from_primes hs hn hT heq hlarge hsquare (hE.trans hd) hcon
  apply (Nat.mul_div_le ..).trans
  have h : T.primeFactors.card ≤ (T.primeFactors \ (s.primeFactors∪E.primeFactors)).card+
      (s.primeFactors∪E.primeFactors).card := card_le_card_sdiff_add_card
  have := card_union_le s.primeFactors E.primeFactors
  dsimp [m]
  omega

#print axioms exact_gap_multiplicity_of_seed
#print axioms many_neutral_subsets
#print axioms seed_cluster_from_primes

end ErdosStraus.BinomialShift
