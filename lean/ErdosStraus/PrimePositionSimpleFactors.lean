import ErdosStraus.FourPrimeTypeIDensity
import ErdosStraus.PrimeDensityDiagonal
import ErdosStraus.SquareDivisorTail

namespace ErdosStraus.PrimePositionSimpleFactors

open Finset Filter FourPrimeTypeIDensity SieveCutoff
open scoped Classical

/-- Some prime q>B in the specified residue class divides p+h exactly once. -/
def hasSimple (h M a B p : ℕ) : Prop := ∃ q∈marked p h M a B, ¬q^2∣p+h

/-- Many distinct repeated prime factors force a square divisor whose
square root already exceeds (log X)². The cutoff is fixed after c is chosen. -/
private theorem eventual_large_square (h M a A₀ : ℕ) (c : ℝ) (hc : 0<c) :
    ∀ᶠ X : ℕ in atTop, ∀ p : ℕ, c*logLog X < ((marked p h M a A₀).card : ℝ) →
      (∀ q∈marked p h M a A₀, q^2∣p+h) → ∃ d : ℕ, (Real.log X)^2≤(d:ℝ) ∧ d^2∣p+h := by
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.exp (4/c))
  have hbase : (0:ℝ)<B := (Real.exp_pos _).trans hB
  have hlogB : 4/c≤Real.log B := (Real.le_log_iff_exp_le hbase).mpr hB.le
  filter_upwards [(logLog_tendsto.const_mul_atTop hc).eventually_ge_atTop (2*(B:ℝ)),
    eventually_ge_atTop (3:ℕ)] with X hsize hX
  intro p hmany hsquare
  let A := marked p h M a A₀
  let S := A \ range B
  have hsub : S ⊆ A := sdiff_subset
  have hcard : A.card≤S.card+B := (card_le_card_sdiff_add_card : A.card≤(A \ range B).card+_).trans_eq (by rw [card_range])
  have hcast : (A.card:ℝ)≤(S.card:ℝ)+(B:ℝ) := by exact_mod_cast hcard
  have hS : c*logLog X/2≤(S.card:ℝ) := by change _ < (A.card:ℝ) at hmany; linarith
  let d := ∏ q∈S,q
  have prime {q : ℕ} (hq : q∈S) := Nat.prime_of_mem_primeFactors (mem_filter.mp (hsub hq)).1
  have hprod : B^S.card≤d := by
    dsimp only [d]; rw [← Finset.prod_const]
    apply prod_le_prod'; intro q hq
    exact Nat.le_of_not_gt (fun h => (mem_sdiff.mp hq).2 (mem_range.mpr h))
  have hpow : d^2∣p+h := by
    dsimp only [d]; rw [← prod_pow]
    apply Finset.prod_dvd_of_isRelPrime _ (fun q hq => hsquare q (hsub hq))
    intro q hq r hr hqr
    exact Nat.coprime_iff_isRelPrime.mp (((Nat.coprime_primes (prime hq) (prime hr)).mpr hqr).pow_left 2 |>.pow_right 2)
  refine ⟨d,le_trans ?_ (by exact_mod_cast hprod : (B:ℝ)^S.card≤d),hpow⟩
  have hlog := Real.log_pos (by exact_mod_cast (show 1<X by omega) : (1:ℝ)<X)
  have hll : 0≤logLog X := by nlinarith only [hsize,hbase,hc]
  have hlogB' : (Real.log B)*c≥4 := by
    have := (div_le_iff₀ hc).mp hlogB; linarith
  have hneed : 2*logLog X ≤ Real.log B*S.card := by
    have hh := mul_le_mul_of_nonneg_left hS (show 0≤Real.log B from (by positivity : (0:ℝ)≤4/c).trans hlogB)
    nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hlogB') hll]
  rw [←Real.log_le_log_iff (by positivity) (pow_pos hbase _)]
  simpa only [Real.log_pow, Nat.cast_ofNat, logLog, mul_comm] using hneed

/-- A power-saving prime exceptional set for a simple factor in any fixed
reduced residue class of any positive shift. -/
theorem few_without_simple (h M a B : ℕ) (hh : 0<h) (hB : h≤B) (hM : 0<M)
    (ha : a<M) (hu : a.Coprime M) (δ : ℝ) (hδ : 0<δ) (ht : δ<1/(32*(M.totient:ℝ))) :
    ∀ᶠ X : ℕ in atTop, (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ ¬hasSimple h M a B p}:ℝ)
      ≤ 7*X*(Real.log X)^(-(1+δ)) := by
  obtain ⟨c,hc,hsieve⟩ := few_shifted_factors_in_class h M a B hh hB hM ha hu δ hδ ht
  have hφ : (1:ℝ)≤M.totient := by exact_mod_cast Nat.succ_le_of_lt (Nat.totient_pos.mpr hM)
  have ht' : δ≤1 := (ht.trans_le ((div_le_iff₀ (by positivity)).mpr (by linarith))).le
  have hlogTop : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsieve,eventual_large_square h M a B c hc,hlogTop.eventually_ge_atTop 2,
    eventually_ge_atTop h] with X hs hlarge hlog hX
  let T := ⌈(Real.log X)^2⌉₊
  let A := {p : ℕ | p<X ∧ p.Prime ∧ ((marked p h M a B).card:ℝ)≤c*logLog X}
  let C := {p : ℕ | p<X ∧ ∃ d : ℕ, T≤d ∧ d^2∣p+h}
  let E := {p : ℕ | p<X ∧ p.Prime ∧ ¬hasSimple h M a B p}
  have finA : A.Finite := (range X).finite_toSet.subset fun p h => mem_range.mpr h.1
  have finC : C.Finite := (range X).finite_toSet.subset fun p h => mem_range.mpr h.1
  have sub : E ⊆ A ∪ C := by
    rintro p ⟨hpX,hp,hbad⟩
    by_cases hlow : ((marked p h M a B).card:ℝ) ≤ c*logLog X
    · exact Or.inl ⟨hpX,hp,hlow⟩
    have hsquare (q : ℕ) (hq : q∈marked p h M a B) : q^2∣p+h := by
      by_contra hn
      exact hbad ⟨q,hq,hn⟩
    obtain ⟨d,hd,hsq⟩ := hlarge p (lt_of_not_ge hlow) hsquare
    exact Or.inr ⟨hpX,d,Nat.ceil_le.mpr hd,hsq⟩
  have hcard : E.ncard≤A.ncard+C.ncard :=
    (Set.ncard_le_ncard sub (finA.union finC)).trans (Set.ncard_union_le _ _)
  have ht : (Real.log X)^2≤(T:ℝ) := Nat.le_ceil _
  have t2 : 2≤T := by exact_mod_cast (show (2:ℝ)≤T by nlinarith only [ht,hlog,sq_nonneg (Real.log X-2)])
  have hC := SquareDivisorTail.count_shift X T h hh t2
  change (C.ncard:ℝ)≤_ at hC
  have hX' : (h:ℝ)≤X := by exact_mod_cast hX
  have hC' : (C.ncard:ℝ)≤4*X*(Real.log X)^(-(1+δ)) := calc
    _ ≤ 2*((X:ℝ)+h)/(T:ℝ) := hC
    _ ≤ (4*X)/(Real.log X)^2 := by
      apply div_le_div₀ (by positivity) (by linarith) (by positivity) ht
    _ = (4*X)*(Real.log X)^(-(2:ℝ)) := by
      rw [Real.rpow_neg (by linarith),Real.rpow_two,div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
  change (A.ncard:ℝ)≤_ at hs
  change (E.ncard:ℝ)≤_
  have hcard' : (E.ncard:ℝ)≤(A.ncard:ℝ)+C.ncard := by exact_mod_cast hcard
  linarith only [hcard',hs,hC']

/-- A logarithmic saving in the count gives zero ordinary density among primes. -/
theorem zero_of_few {E : ℕ → Prop} {δ : ℝ} (hδ : 0<δ)
    (count : ∀ᶠ X : ℕ in atTop, (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ E p}:ℝ)
      ≤ 7*X*(Real.log X)^(-(1+δ))) :
    Tendsto (PrimeDensityDiagonal.primeShare E) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g:=fun _ : ℕ => (0:ℝ)) (h:=fun X : ℕ => (28/Real.log 2)*(Real.log X)^(-δ))
    tendsto_const_nhds ?_ ?_ ?_
  · simpa using (tendsto_const_nhds (x:=28/Real.log 2)).mul ((tendsto_rpow_neg_atTop hδ).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  · exact Eventually.of_forall fun X => by unfold PrimeDensityDiagonal.primeShare; positivity
  filter_upwards [count,eventually_ge_atTop (10:ℕ)] with X hcount hX
  have hlog := Real.log_pos (by exact_mod_cast (show 1<X by omega) : (1:ℝ)<X)
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hlower := BinomialShift.prime_count_interval_lower hX
  have hXpos : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hpos : 0<(((range X).filter Nat.Prime).card:ℝ) :=
    (div_pos (mul_pos (by positivity) hXpos) hlog).trans_le hlower
  unfold PrimeDensityDiagonal.primeShare
  apply (div_le_iff₀ hpos).mpr
  apply hcount.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hlower (by positivity))
  change 7*X*(Real.log X)^(-(1+δ))≤_
  rw [show -(1+δ)=(-1:ℝ)+(-δ) by ring,Real.rpow_add hlog,Real.rpow_neg_one]
  apply le_of_eq
  field_simp
  ring

#print axioms few_without_simple
#print axioms zero_of_few

end ErdosStraus.PrimePositionSimpleFactors
