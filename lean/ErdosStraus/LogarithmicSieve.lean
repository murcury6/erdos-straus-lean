import ErdosStraus.PolynomialSieveCertificate
import ErdosStraus.FactorialSieveTail
import ErdosStraus.SieveCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ErdosStraus.BinomialShift

open Filter Finset Real
open ErdosStraus.SieveCutoff

theorem eventually_sqrt_error (H : ℝ) :
    ∀ᶠ X : ℕ in atTop, Real.sqrt X ≤ (X:ℝ)*(Real.log X)^(-(H+1)) := by
  have h := (isLittleO_log_rpow_rpow_atTop (H+1) (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_gt_atTop (1:ℕ)] with X hX h1
  have hXpos : 1<(X:ℝ) := by exact_mod_cast h1
  have hl := Real.log_pos hXpos
  have hpow : Real.log X ^ (H+1) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hl.le _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _),one_mul] using hX
  rw [Real.rpow_neg hl.le,← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hl _)).mpr
  calc
    _ ≤ Real.sqrt X * Real.sqrt X := mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg _)

private theorem log_multiplicity_threshold (b X : ℕ) (w : ℝ) (hX : 1<(X:ℝ))
    (hsize : 2*((b:ℝ)+1) ≤ w * logLog X) :
    ∃ L : ℕ, ((b*L:ℕ):ℝ) ≤ w * logLog X ∧
      (Real.log X) ^ (w * Real.log 2 / (2*((b:ℝ)+1))) ≤ (2:ℝ)^L := by
  let d : ℝ := (b:ℝ)+1
  let t := w * logLog X
  have hd : 0<d := by dsimp [d]; positivity
  have ht : 0≤t := by dsimp [t]; linarith
  let L := ⌊t/d⌋₊
  have hlow : (L:ℝ) ≤ t/d := Nat.floor_le (div_nonneg ht hd.le)
  have hupp : t/d < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have h2 : 2 ≤ t/d := (le_div_iff₀ hd).mpr hsize
  refine ⟨L,?_,?_⟩
  · push_cast
    calc
      (b:ℝ)*L ≤ d*L := mul_le_mul_of_nonneg_right (by dsimp [d]; linarith) (Nat.cast_nonneg _)
      _ ≤ t := by simpa [mul_comm] using (le_div_iff₀ hd).mp hlow
  · rw [← Real.rpow_natCast (2:ℝ) L,Real.rpow_def_of_pos (Real.log_pos hX),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.exp_le_exp]
    have hh : (t/d)/2 ≤ L := by linarith
    calc
      _ = Real.log 2 * ((t/d)/2) := by dsimp [t,d,logLog]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.log_pos (by norm_num)).le

/-- Numerical consequence of the finite certificate for any weighted prime
mass between the two stated multiples of log log X. -/
private theorem bound_from_mass {X : ℕ} {b L m : ℕ} {H K v E w : ℝ}
    (hX : 1<(X:ℝ)) (hv : 0≤v)
    (hlow : (H+w)*logLog X ≤ v) (high : v≤K*logLog X)
    (hm : (Real.exp 1*K+(H+w))*logLog X ≤ (2*m:ℕ))
    (hL : ((b*L:ℕ):ℝ)≤w*logLog X)
    (herr : E ≤ (X:ℝ)*(Real.log X)^(-(H+w))) :
    2^(b*L) * ((X:ℝ)*(Real.exp (-v) + v^(2*m+1)/(2*m+1).factorial) + E) ≤
      3*X*(Real.log X)^(-H) := by
  let D := (Real.log X)^(-(H+w))
  have hd : 0≤D := (Real.rpow_pos_of_pos (Real.log_pos hX) _).le
  have hexp : Real.exp (-v) ≤ D := by
    dsimp [D]
    rw [Real.rpow_def_of_pos (Real.log_pos hX), Real.exp_le_exp]
    dsimp [logLog] at hlow
    linarith
  have htail := FiniteSieve.factorial_tail_le_log_rpow hX hv high hm
  have hpen : (2:ℝ)^(b*L) ≤ (Real.log X)^w := by
    calc
      _ ≤ (Real.exp 1)^(b*L) := by
        apply pow_le_pow_left₀ (by norm_num)
        linarith only [Real.add_one_le_exp (1:ℝ)]
      _ = _ := Real.exp_one_pow _
      _ ≤ Real.exp (w*logLog X) := Real.exp_le_exp.mpr hL
      _ = (Real.log X)^w := by rw [Real.rpow_def_of_pos (Real.log_pos hX),mul_comm]; rfl
  have hr : (Real.log X)^w * D = (Real.log X)^(-H) := by
    change (Real.log X)^w * (Real.log X)^(-(H+w)) = _
    rw [← Real.rpow_add (Real.log_pos hX)]
    congr 1; ring
  have hs : (X:ℝ)*(Real.exp (-v)+v^(2*m+1)/(2*m+1).factorial)+E ≤ 3*X*D := by
    have h := mul_le_mul_of_nonneg_left (add_le_add hexp htail) (Nat.cast_nonneg X)
    change E≤(X:ℝ)*D at herr
    linarith
  calc
    _ ≤ (2:ℝ)^(b*L)*(3*X*D) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ (Real.log X)^w*(3*X*D) := mul_le_mul_of_nonneg_right hpen (by positivity)
    _ = _ := by rw [← hr]; ring

/-- A finite family of shifts and a system of sound prime residue marks
for an integer sequence. At most one class per shift is needed at a prime. -/
structure ShiftMarkSystem (k : ℕ) (f : ℕ → ℕ) where
  shifts : Finset ℕ
  residues : ℕ → Finset ℕ
  reduced : ∀ q, residues q ⊆ range q
  number : ∀ q, (residues q).card ≤ shifts.card
  shift : ∀ j, ∀ h ∈ shifts, h<f j ∧ k ∣ f j+h
  sound : ∀ j q, q.Prime → ¬q ∣ k → j%q ∈ residues q →
    ∃ h ∈ shifts, h ∣ q+1 ∧ q ∣ f j+h

def sievePrimes (k Z : ℕ) : Finset ℕ :=
  ((range (Z+1)).filter fun q => q.Prime ∧ ¬q ∣ k)

noncomputable def ShiftMarkSystem.mass {k : ℕ} {f : ℕ → ℕ} (S : ShiftMarkSystem k f)
    (Z : ℕ) : ℝ := ∑ q ∈ sievePrimes k Z, (1/2:ℝ)*((S.residues q).card/(q:ℝ))

/-- Select just enough local weight. The overshoot costs at most one summand. -/
theorem exists_subsum_within_one_weight {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hcap : ∀ i ∈ s, f i ≤ b) (hs : a ≤ ∑ i ∈ s, f i) :
    ∃ t ⊆ s, a ≤ ∑ i ∈ t, f i ∧ ∑ i ∈ t, f i ≤ a+b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp,hs,by simpa using add_nonneg ha hb⟩
  | @insert i s hi ih =>
    by_cases h : a ≤ ∑ j ∈ s, f j
    · obtain ⟨t,ht,h1,h2⟩ := ih (fun j hj => hcap j (mem_insert_of_mem hj)) h
      exact ⟨t,ht.trans (subset_insert ..),h1,h2⟩
    · refine ⟨insert i s,Subset.rfl,hs,?_⟩
      rw [sum_insert hi]
      linarith [hcap i (mem_insert_self ..)]

set_option maxHeartbeats 1200000 in
/-- Every property forced by a shift with sufficiently many prime hits
inherits the logarithmic exception bound. -/
theorem logarithmic_exception_of_shift_hits {k : ℕ} {f : ℕ → ℕ}
    (S : ShiftMarkSystem k f) (good : ℕ → ℝ → Prop)
    (down : ∀ j, Antitone (good j)) {H w : ℝ} (hH : 0<H) (hw : 0<w)
    (hmass : ∀ᶠ Z : ℕ in atTop, 2*(H+w)*logLog Z ≤ S.mass Z)
    (fromHits : ∀ j Z L : ℕ, S.shifts.card*L < ∑ h∈S.shifts,(shiftPrimeHits k (f j) h Z).card →
      good j ((2:ℝ)^L)) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {j | j<X ∧ ¬good j ((Real.log X)^ε)} : ℝ) ≤ 3*X*(Real.log X)^(-H) := by
  classical
  let b := S.shifts.card
  let K := H+w+1
  let C := Real.exp 1*K+(H+w)
  have hK : 0<K := by dsimp [K]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨w*Real.log 2 / (2*((b:ℝ)+1)),div_pos (mul_pos hw (Real.log_pos (by norm_num))) (by positivity),?_⟩
  filter_upwards [eventually_gt_atTop (1:ℕ),primeCutoff_tendsto.eventually_gt_atTop (1:ℕ),
    primeCutoff_tendsto.eventually hmass,(logLog_tendsto.const_mul_atTop hw).eventually_ge_atTop (2*((b:ℝ)+1)),
    logLog_tendsto.eventually_ge_atTop 1,
    eventual_cutoffs (2*(b:ℝ)) C (by positivity) hC,eventually_sqrt_error (H+w-1)]
    with X hX hz hmassZ hscale hlog hcut hsqrt
  let Z := primeCutoff X
  let m := depth C X
  have hX' : 1<(X:ℝ) := by exact_mod_cast hX
  have hz' : 1<(Z:ℝ) := by exact_mod_cast hz
  obtain ⟨hdepth,_,hzX,hratio,herror⟩ := hcut
  have hfull : (H+w)*logLog X≤S.mass Z := by
    have h := mul_le_mul_of_nonneg_left hratio (by positivity : 0≤2*(H+w))
    linarith only [h,hmassZ]
  let weight (q : ℕ) := (1/2:ℝ)*((S.residues q).card/(q:ℝ))
  have hcap (q : ℕ) (hq : q ∈ sievePrimes k Z) : weight q ≤ 1 := by
    have hqpos := (Finset.mem_filter.mp hq).2.1.pos
    have hc := (card_le_card (S.reduced q)).trans_eq (card_range q)
    have hdiv : ((S.residues q).card:ℝ)/q ≤ 1 := (div_le_one (by exact_mod_cast hqpos)).mpr
      (by exact_mod_cast hc)
    dsimp [weight]; linarith
  obtain ⟨s,hsSubset,hv₁,hupper⟩ := exists_subsum_within_one_weight (sievePrimes k Z) weight
    (a:=(H+w)*logLog X) (b:=1) (mul_nonneg (by positivity) (by linarith)) zero_le_one hcap hfull
  let v := ∑ q ∈ s, weight q
  have hv₀ : 0≤v := Finset.sum_nonneg fun q _ => by dsimp [weight]; positivity
  have hv₂ : v ≤ K*logLog X := by dsimp [K]; linarith only [hupper,hlog]
  have hm : (Real.exp 1*K+(H+w))*logLog X ≤ (2*m:ℕ) :=
    hdepth.trans (by exact_mod_cast (show m≤2*m by omega))
  obtain ⟨L,hpen,hthreshold⟩ := log_multiplicity_threshold b X w hX' hscale
  have memS {q : ℕ} (hq : q∈s) : q.Prime ∧ ¬q∣k ∧ q≤Z := by
    obtain ⟨hqr,hqp,hqk⟩ := Finset.mem_filter.mp (hsSubset hq)
    exact ⟨hqp,hqk,Nat.lt_succ_iff.mp (Finset.mem_range.mp hqr)⟩
  have hsCard : s.card ≤ Z+1 := (Finset.card_le_card (hsSubset.trans (Finset.filter_subset ..))).trans_eq
    (Finset.card_range _)
  have hsum : (∑ q ∈ s,(1/2:ℝ)*(S.residues q).card) ≤ 2*(b:ℝ)*Z := by
    calc
      _ ≤ ∑ _q ∈ s, (b:ℝ) := Finset.sum_le_sum fun q _ => by
        have hc : ((S.residues q).card:ℝ) ≤ b := by exact_mod_cast S.number q
        linarith [Nat.cast_nonneg (α:=ℝ) (S.residues q).card]
      _ = (s.card:ℝ)*b := by simp
      _ ≤ ((Z:ℝ)+1)*b := mul_le_mul_of_nonneg_right (by exact_mod_cast hsCard) (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg (by positivity : (0:ℝ)≤b) (sub_nonneg.mpr hz'.le)]
  have hbase : (0:ℝ) ≤ 1+∑ q ∈ s,(1/2:ℝ)*(S.residues q).card :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun q _ => by positivity)
  rw [sub_add_cancel] at hsqrt
  have hE := (pow_le_pow_left₀ hbase (add_le_add_left hsum 1) (2*m)).trans
    (herror.trans hsqrt)
  apply le_trans _ (bound_from_mass hX' hv₀ hv₁ hv₂ hm hpen hE)
  apply finite_sieve_of_marked_hits s S.residues X (b*L) m _ (fun q h => (memS h).1)
    (fun q _ => S.reduced q)
  intro j _ hcount
  apply down j hthreshold
  exact fromHits j Z L (hcount.trans_le (marked_card_le_shift_hits S.shifts s S.residues
    k (f j) j Z (fun q h => (memS h).1) (fun q h => (memS h).2.2)
    (fun q h => (memS h).2.1) (fun q h => S.sound j q (memS h).1 (memS h).2.1)))

/-- Sufficient prime mass implies a power of log X many strictly ordered
triples outside O(X/(log X)^H) indices. -/
theorem logarithmic_exception_of_lower_mass {k : ℕ} {f : ℕ → ℕ} (hk : 0<k)
    (hf : ∀ j, 0<f j) (S : ShiftMarkSystem k f) {H w : ℝ} (hH : 0<H) (hw : 0<w)
    (hmass : ∀ᶠ Z : ℕ in atTop, 2*(H+w)*logLog Z ≤ S.mass Z) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {j | j<X ∧ ¬∃ W : Finset (ℕ × ℕ × ℕ),
        (Real.log X)^ε ≤ (W.card:ℝ) ∧ ∀ r ∈ W, StrictRepresentation k (f j) r} : ℝ)
        ≤ 3*X*(Real.log X)^(-H) := by
  refine logarithmic_exception_of_shift_hits S (fun j t => ∃ W : Finset (ℕ × ℕ × ℕ),
    t≤(W.card:ℝ) ∧ ∀ r∈W, StrictRepresentation k (f j) r) ?_ hH hw hmass ?_
  · rintro _ _ _ ht ⟨W,hW,hs⟩
    exact ⟨W,ht.trans hW,hs⟩
  · intro j Z L h
    obtain ⟨R,hr,hs⟩ := many_representations_of_shift_hits S.shifts k (f j) Z L hk
      (hf j) (S.shift j) h
    exact ⟨R,by exact_mod_cast hr,hs⟩

/-- The original two-sided criterion follows by using the lower estimate alone. -/
theorem logarithmic_exception_of_prime_mass {k : ℕ} {f : ℕ → ℕ} (hk : 0<k)
    (hf : ∀ j, 0<f j) (S : ShiftMarkSystem k f) {H K : ℝ} (hH : 0<H) (_hK : 0<K)
    (hmass : ∀ᶠ Z : ℕ in atTop, 2*(H+1)*logLog Z ≤ S.mass Z ∧ S.mass Z ≤ K*logLog Z) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {j | j<X ∧ ¬∃ W : Finset (ℕ × ℕ × ℕ),
        (Real.log X)^ε ≤ (W.card:ℝ) ∧ ∀ r ∈ W, StrictRepresentation k (f j) r} : ℝ)
        ≤ 3*X*(Real.log X)^(-H) :=
  logarithmic_exception_of_lower_mass hk hf S hH zero_lt_one (hmass.mono fun _ h => h.1)

#print axioms logarithmic_exception_of_lower_mass
#print axioms logarithmic_exception_of_prime_mass

end ErdosStraus.BinomialShift
