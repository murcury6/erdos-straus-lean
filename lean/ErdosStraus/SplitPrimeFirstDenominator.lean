import ErdosStraus.SplitPrimePolynomial
import ErdosStraus.RatioClusters
import ErdosStraus.QuantitativeQuadratic

namespace ErdosStraus.BinomialShift

open Filter Finset Polynomial ErdosStraus.SieveCutoff ErdosStraus.SplitPrimePolynomial
open scoped Classical

/-- For s dividing 2 and any progression where k divides P(x)+s, the exact
first denominator (P(x)+s)/k admits many squarefree ratios at almost every index. -/
theorem all_degrees_exact_first_denominator (P : Polynomial ℤ) (k A M s : ℕ)
    (hdeg : 0<P.natDegree) (hl : 0<P.leadingCoeff) (hk : 0<k) (hM : 0<M)
    (hs : s∣2) (hi : ∀ j : ℕ, (k:ℤ) ∣ P.eval ((A+M*j:ℕ):ℤ)+(s:ℤ)) :
    LogAbundance (fun j => HasExactRatioCluster k
      (P.eval ((A+M*j:ℕ):ℤ)).toNat s) (1/(64*(P.natDegree:ℝ))) := by
  classical
  let F := P+Polynomial.C (s:ℤ)
  have hD := P.natDegree_pos_iff_degree_pos.mp hdeg
  have hFC : (Polynomial.C (s:ℤ)).degree<P.degree := Polynomial.degree_C_le.trans_lt hD
  have hF : 0<F.natDegree := by rwa [show F.natDegree=P.natDegree from
    natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hFC)]
  let B := max (max k M) 2
  have hspos := Nat.pos_of_dvd_of_pos hs (by decide)
  let d := F.natDegree
  have hd : 0<d := hF
  have hpr := polynomial_root_prime_mass F hF B
  have hp1 : 0<(P-Polynomial.C (s:ℤ)).leadingCoeff := by
    rw [Polynomial.leadingCoeff_sub_of_degree_lt hFC]; exact hl
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (eventually_pos_polynomial _ hp1)
  let x (j : ℕ) := A+M*(J+j)
  let f (j : ℕ) := (P.eval (x j:ℤ)).toNat
  have habove (j : ℕ) : (s:ℤ)<P.eval (x j:ℤ) := by
    have hj := hJ (x j) ((Nat.le_add_right J j).trans
      ((Nat.le_mul_of_pos_left _ hM).trans (Nat.le_add_left ..)))
    simpa using hj
  have hfcast (j : ℕ) : (f j:ℤ)=P.eval (x j:ℤ) := Int.toNat_of_nonneg (by have := habove j; omega)
  have hf (j : ℕ) : s<f j := by have := hfcast j; have := habove j; omega
  let ok (q : ℕ) := q.Prime ∧ B<q ∧ HasRootAt F q
  have loc (q : ℕ) (hq : ok q) : ∃ u<q, ∀ j : ℕ, j%q=u → q∣f j+s := by
    obtain ⟨hp,hcut,z,hz⟩ := hq
    obtain ⟨u,hu⟩ := QuadraticDensity.index_attains hp (A+M*J) M hM
      (((le_max_right ..).trans (le_max_left ..)).trans_lt hcut) z
    refine ⟨u%q,Nat.mod_lt _ hp.pos,?_⟩
    intro j hj
    have hv : ((x j:ℕ):ZMod q)=z := by
      rw [show x j=(A+M*J)+M*j by dsimp [x]; ring]; exact hu j hj
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_add,hfcast]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    change (Int.castRingHom (ZMod q)) (P.eval (x j:ℤ)+(s:ℤ))=0
    rw [map_add,← Polynomial.eval₂_at_apply]
    simpa [F,hv] using hz
  let residues (q : ℕ) : Finset ℕ := if hq : ok q then {(loc q hq).choose} else ∅
  let S : ShiftMarkSystem k f := {
    shifts := {s}
    residues := residues
    reduced := by
      intro q
      dsimp only [residues]; split
      · rename_i hq; simpa using (loc q hq).choose_spec.1
      · simp
    number := by intro q; dsimp only [residues]; split <;> simp
    shift := by
      intro j w hw
      obtain rfl : w=s := mem_singleton.mp hw
      refine ⟨hf j,Int.natCast_dvd_natCast.mp ?_⟩
      rw [Nat.cast_add,hfcast]
      exact hi (J+j)
    sound := by
      intro j q _ _ hj
      dsimp only [residues] at hj
      split at hj
      · rename_i hq
        have hq2 : 2<q := (le_max_right ..).trans_lt hq.2.1
        obtain ⟨v,hv⟩ := hq.1.odd_of_ne_two (by omega)
        exact ⟨s,mem_singleton_self _,hs.trans ⟨v+1,by omega⟩,
          (loc q hq).choose_spec.2 j (mem_singleton.mp hj)⟩
      · simp at hj
  }
  let H := 1/(64*(d:ℝ))
  have hH : 0<H := by dsimp [H]; positivity
  have hm : ∀ᶠ Z : ℕ in atTop, 2*(H+H)*logLog Z ≤ S.mass Z := by
    filter_upwards [hpr] with Z hz
    let T := (range (Z+1)).filter ok
    have sub : T⊆sievePrimes k Z := by
      intro q hq
      obtain ⟨hr,hp,hcut,_⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hr,hp,fun hdv =>
        (not_le_of_gt (((le_max_left ..).trans (le_max_left ..)).trans_lt hcut)) (Nat.le_of_dvd hk hdv)⟩
    have hb : (1/2:ℝ)*(∑ q∈T,(q:ℝ)⁻¹) ≤ S.mass Z := by
      rw [Finset.mul_sum]
      unfold ShiftMarkSystem.mass
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
      apply sum_le_sum; intro q hq
      have hq' : ok q := (mem_filter.mp hq).2
      simp [S,residues,hq',one_div]
    apply le_trans _ hb
    change Real.log (Real.log Z)/(8*(d:ℝ)) ≤ ∑ q∈T,(q:ℝ)⁻¹ at hz
    calc
      _ = (1/2:ℝ)*(Real.log (Real.log Z)/(8*(d:ℝ))) := by dsimp [H,logLog]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hz (by norm_num)
  have he := logarithmic_exception_of_shift_hits S (fun j => HasExactRatioCluster k (f j) s)
    (fun _ _ _ ht h => h.mono ht) hH hH hm (fun j Z L hh => by
      simpa [S] using exact_ratio_cluster_of_shift_hits S.shifts k (f j) Z L hk
        (hspos.trans (hf j)) (S.shift j) hh)
  obtain ⟨e,he,h⟩ := he
  have ht : LogAbundance (fun j => HasExactRatioCluster k (P.eval ((A+M*j:ℕ):ℤ)).toNat s) H :=
    logAbundance_of_tail (J:=J) ⟨e,he,3,by norm_num,h⟩
  simpa [H,d,show F.natDegree=P.natDegree from
    natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hFC)] using ht

/-- On a progression where k divides P(x)+1, the minimal first denominator
admits many completions with distinct squarefree ratios. -/
theorem all_degrees_first_denominator (P : Polynomial ℤ) (k A M : ℕ)
    (hdeg : 0<P.natDegree) (hl : 0<P.leadingCoeff) (hk : 0<k) (hM : 0<M)
    (hi : ∀ j : ℕ, (k:ℤ) ∣ P.eval ((A+M*j:ℕ):ℤ)+1) :
    LogAbundance (fun j => HasRatioCluster k
      (P.eval ((A+M*j:ℕ):ℤ)).toNat 1) (1/(64*(P.natDegree:ℝ))) := by
  have h := all_degrees_exact_first_denominator P k A M 1 hdeg hl hk hM (one_dvd _) (by simpa using hi)
  exact h.mono (fun _ _ hc => hc.bounded le_rfl)

#print axioms all_degrees_exact_first_denominator
#print axioms all_degrees_first_denominator

/-- A single residue check guarantees the fixed shift throughout a progression. -/
theorem all_degrees_exact_first_denominator_of_congruence (P : Polynomial ℤ) (k A M s : ℕ)
    (hdeg : 0<P.natDegree) (hl : 0<P.leadingCoeff) (hk : 0<k) (hM : 0<M)
    (hs : s∣2) (hstep : k∣M) (hbase : (k:ℤ)∣P.eval (A:ℤ)+(s:ℤ)) :
    LogAbundance (fun j => HasExactRatioCluster k
      (P.eval ((A+M*j:ℕ):ℤ)).toNat s) (1/(64*(P.natDegree:ℝ))) := by
  apply all_degrees_exact_first_denominator P k A M s hdeg hl hk hM hs
  intro j
  let x : ℤ := ((A+M*j:ℕ):ℤ)
  have hdiff : (k:ℤ)∣x-A := by
    simpa [x] using dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hstep) (j:ℤ)
  have h := dvd_add (hdiff.trans (Polynomial.sub_dvd_eval_sub x (A:ℤ) P)) hbase
  convert h using 1
  ring

theorem all_degrees_first_denominator_of_congruence (P : Polynomial ℤ) (k A M : ℕ)
    (hdeg : 0<P.natDegree) (hl : 0<P.leadingCoeff) (hk : 0<k) (hM : 0<M)
    (hstep : k∣M) (hbase : (k:ℤ)∣P.eval (A:ℤ)+1) :
    LogAbundance (fun j => HasRatioCluster k
      (P.eval ((A+M*j:ℕ):ℤ)).toNat 1) (1/(64*(P.natDegree:ℝ))) := by
  have h := all_degrees_exact_first_denominator_of_congruence P k A M 1 hdeg hl hk hM
    (one_dvd _) hstep (by simpa using hbase)
  exact h.mono (fun _ _ hc => hc.bounded le_rfl)

/-- The second admissible class gives the exact first denominator (P(x)+2)/k
with the same exceptional-set exponent as the gap-one class. -/
theorem all_degrees_gap_two_of_congruence (P : Polynomial ℤ) (k A M : ℕ)
    (hdeg : 0<P.natDegree) (hl : 0<P.leadingCoeff) (hk : 0<k) (hM : 0<M)
    (hstep : k∣M) (hbase : (k:ℤ)∣P.eval (A:ℤ)+2) :
    LogAbundance (fun j => HasExactRatioCluster k
      (P.eval ((A+M*j:ℕ):ℤ)).toNat 2) (1/(64*(P.natDegree:ℝ))) := by
  exact all_degrees_exact_first_denominator_of_congruence P k A M 2 hdeg hl hk hM
    (dvd_refl 2) hstep (by simpa using hbase)

#print axioms all_degrees_first_denominator_of_congruence
#print axioms all_degrees_gap_two_of_congruence

end ErdosStraus.BinomialShift
