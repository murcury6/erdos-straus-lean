import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace ErdosStraus.FiniteSieve

open Finset

variable {ι : Type*}

/-- The sum of the products of the weights over all subsets of size r. -/
noncomputable def symmetricSum (s : Finset ι) (p : ι → ℝ) (r : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard r, ∏ i ∈ t, p i

/-- Inclusion-exclusion truncated after the term of degree m. -/
noncomputable def truncation (s : Finset ι) (p : ι → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range (m+1), (-1)^j * symmetricSum s p j

private theorem symmetric_zero (s : Finset ι) (p : ι → ℝ) : symmetricSum s p 0 = 1 := by
  simp [symmetricSum]

private theorem symmetric_insert [DecidableEq ι] {s : Finset ι} {i : ι}
    (hi : i ∉ s) (p : ι → ℝ) (r : ℕ) :
    symmetricSum (insert i s) p (r+1) = symmetricSum s p (r+1) + p i * symmetricSum s p r := by
  classical
  have hnot {j : ℕ} {u : Finset ι} (hu : u ∈ s.powersetCard j) : i ∉ u :=
    fun h => hi ((mem_powersetCard.mp hu).1 h)
  have hdis : Disjoint (s.powersetCard (r+1)) ((s.powersetCard r).image (insert i)) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    obtain ⟨v,_,rfl⟩ := mem_image.mp hv
    exact hnot hu (mem_insert_self ..)
  rw [symmetricSum, powersetCard_succ_insert hi, sum_union hdis, sum_image]
  · simp only [symmetricSum,mul_sum]
    congr 1
    exact sum_congr rfl fun u hu => prod_insert (hnot hu)
  · intro u hu v hv h
    simpa [hnot hu,hnot hv] using congrArg (fun z : Finset ι => z.erase i) h

private theorem truncation_zero (s : Finset ι) (p : ι → ℝ) : truncation s p 0 = 1 := by
  simp [truncation,symmetric_zero]

private theorem truncation_succ (s : Finset ι) (p : ι → ℝ) (m : ℕ) :
    truncation s p (m+1) = truncation s p m + (-1)^(m+1) * symmetricSum s p (m+1) :=
  sum_range_succ ..

private theorem truncation_insert [DecidableEq ι] {s : Finset ι} {i : ι}
    (hi : i ∉ s) (p : ι → ℝ) (m : ℕ) :
    truncation (insert i s) p (m+1) = truncation s p (m+1) - p i * truncation s p m := by
  induction m with
  | zero => simp [truncation_succ,truncation_zero,symmetric_insert hi,symmetric_zero]; ring
  | succ m ih =>
    rw [truncation_succ (insert i s),ih,symmetric_insert hi,truncation_succ s p (m+1),
      truncation_succ s p m]
    simp only [pow_succ]; ring

private theorem signed_remainder (s : Finset ι) (p : ι → ℝ)
    (h : ∀ i ∈ s, p i ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    0 ≤ (-1)^m * (truncation s p m - ∏ i ∈ s, (1-p i)) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    have he (j : ℕ) : truncation (∅ : Finset ι) p j = 1 := by
      induction j with
      | zero => exact truncation_zero ..
      | succ j ih =>
        have hzero : (∅ : Finset ι).powersetCard (j+1) = ∅ := powersetCard_eq_empty.mpr (by simp)
        simp [truncation_succ,ih,symmetricSum,hzero]
    simp [he]
  | @insert i s hi ih =>
    have hs := fun j (hj : j ∈ s) => h j (mem_insert_of_mem hj)
    have hp := h i (mem_insert_self ..)
    cases m with
    | zero =>
      simp only [pow_zero,one_mul,truncation_zero,sub_nonneg]
      exact prod_le_one (fun j hj => sub_nonneg.mpr (h j hj).2)
        (fun j hj => sub_le_self _ (h j hj).1)
    | succ m =>
      rw [truncation_insert hi,prod_insert hi]
      have h₁ := ih hs (m+1)
      have h₂ := mul_nonneg hp.1 (ih hs m)
      simp only [pow_succ] at h₁ ⊢
      linarith only [h₁,h₂]

/-- The odd and even Bonferroni sums enclose the product of the avoidance
probabilities. Their gap is exactly the first omitted symmetric sum. -/
theorem weighted_bonferroni (s : Finset ι) (p : ι → ℝ)
    (h : ∀ i ∈ s, p i ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    truncation s p (2*m+1) ≤ ∏ i ∈ s, (1-p i) ∧
      (∏ i ∈ s, (1-p i)) ≤ truncation s p (2*m) ∧
      truncation s p (2*m) - truncation s p (2*m+1) = symmetricSum s p (2*m+1) := by
  have he : (-1:ℝ)^(2*m) = 1 := by rw [pow_mul]; norm_num
  have ho : (-1:ℝ)^(2*m+1) = -1 := by rw [pow_succ,he]; norm_num
  have h₁ := signed_remainder s p h (2*m)
  have h₂ := signed_remainder s p h (2*m+1)
  rw [he,one_mul] at h₁
  rw [ho,neg_one_mul] at h₂
  exact ⟨by linarith,by linarith,by rw [truncation_succ,ho]; ring⟩

private theorem first_two_binomial (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℕ) :
    a^(r+1) + ((r:ℝ)+1)*b*a^r ≤ (a+b)^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
    have hpos : 0 ≤ ((r:ℝ)+1)*b^2*a^r := by positivity
    simp only [Nat.cast_succ,pow_succ] at h ⊢
    nlinarith only [h,hpos]

/-- The first omitted symmetric sum is at most the power of the total
weight divided by the factorial, also when that weight is zero. -/
theorem symmetricSum_le_power_div_factorial (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (r : ℕ) :
    symmetricSum s p r ≤ (∑ i ∈ s, p i)^r / r.factorial := by
  apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos r : (0:ℝ) < r.factorial)).mpr
  rw [mul_comm]
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp [symmetric_zero]
    | succ j =>
      have hz : (∅ : Finset ι).powersetCard (j+1) = ∅ := powersetCard_eq_empty.mpr (by simp)
      simp [symmetricSum,hz]
  | @insert i s hi ih =>
    have hs := fun j (hj : j ∈ s) => hp j (mem_insert_of_mem hj)
    have hpi := hp i (mem_insert_self ..)
    cases r with
    | zero => simp [symmetric_zero]
    | succ j =>
      have h₁ := ih hs (j+1)
      have h₂ := mul_le_mul_of_nonneg_left (ih hs j) (mul_nonneg (by positivity : 0 ≤ (j:ℝ)+1) hpi)
      rw [symmetric_insert hi,sum_insert hi,add_comm (p i)]
      have h := first_two_binomial (∑ z ∈ s, p z) (p i) (sum_nonneg hs) hpi j
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at h₁ ⊢
      linarith only [h₁,h₂,h]

/-- Bound the even truncation using just the total of the probabilities.
This is the main term in the finite upper sieve. -/
theorem truncation_le_exp_add_tail (s : Finset ι) (p : ι → ℝ)
    (h : ∀ i ∈ s, p i ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    truncation s p (2*m) ≤ Real.exp (-(∑ i ∈ s, p i)) +
      (∑ i ∈ s, p i)^(2*m+1) / (2*m+1).factorial := by
  obtain ⟨hodd,_,hgap⟩ := weighted_bonferroni s p h m
  have hexp : (∏ i ∈ s, (1-p i)) ≤ Real.exp (-(∑ i ∈ s, p i)) := by
    rw [← sum_neg_distrib,Real.exp_sum]
    apply prod_le_prod (fun i hi => sub_nonneg.mpr (h i hi).2)
    intro i _
    linarith only [Real.add_one_le_exp (-p i)]
  have htail := symmetricSum_le_power_div_factorial s p (fun i hi => (h i hi).1) (2*m+1)
  linarith only [hodd,hgap,hexp,htail]

variable {α : Type*}

/-- A finite set of observations may have dependent hits. Errors in their
intersection moments through the truncation order suffice for the same
upper sieve, with the sum of these errors added. -/
theorem finite_sieve_moment_bound (U : Finset α) (s : Finset ι) (w : α → ι → ℝ)
    (p : ι → ℝ) (err : ℕ → ℝ) (m : ℕ)
    (hw : ∀ x ∈ U, ∀ i ∈ s, w x i ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ i ∈ s, p i ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ j ≤ 2*m,
      |(∑ x ∈ U, symmetricSum s (w x) j) - (U.card:ℝ)*symmetricSum s p j| ≤ err j) :
    (∑ x ∈ U, ∏ i ∈ s, (1-w x i)) ≤ (U.card:ℝ) *
      (Real.exp (-(∑ i ∈ s, p i)) + (∑ i ∈ s, p i)^(2*m+1) / (2*m+1).factorial) +
      ∑ j ∈ range (2*m+1), err j := by
  have h₁ : (∑ x ∈ U, ∏ i ∈ s, (1-w x i)) ≤ ∑ x ∈ U, truncation s (w x) (2*m) :=
    sum_le_sum fun x hx => (weighted_bonferroni s (w x) (hw x hx) m).2.1
  have h₂ : (∑ x ∈ U, truncation s (w x) (2*m)) ≤
      (U.card:ℝ)*truncation s p (2*m) + ∑ j ∈ range (2*m+1), err j := by
    unfold truncation
    rw [sum_comm,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    rw [← mul_sum]
    have hb := le_abs_self ((-1:ℝ)^j * ((∑ x ∈ U, symmetricSum s (w x) j) -
      (U.card:ℝ)*symmetricSum s p j))
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at hb
    have he := hm j (by simpa only [mem_range,Nat.lt_succ_iff] using hj)
    linarith only [hb,he]
  exact h₁.trans (h₂.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (truncation_le_exp_add_tail s p hp m) (Nat.cast_nonneg U.card)) _))

/-- The product of the complementary weights depends only on the number of hits. -/
theorem weighted_hit_product (θ : ℝ) (s : Finset ι) (hit : ι → Prop) [DecidablePred hit] :
    (∏ i ∈ s, (1-(if hit i then θ else 0))) =
      (1-θ)^(s.filter hit).card := by
  calc
    _ = ∏ i ∈ s, (if hit i then (1-θ) else 1) := by
      apply prod_congr rfl
      intro i _
      split <;> norm_num
    _ = ∏ _i ∈ s.filter hit, (1-θ) := (prod_filter ..).symm
    _ = _ := prod_const ..

private theorem weighted_intersection_moment (θ : ℝ) [DecidableEq ι] (U : Finset α)
    (hits : α → Finset ι) (t : Finset ι) :
    (∑ x ∈ U, ∏ i ∈ t, (if i ∈ hits x then θ else 0)) =
      ((U.filter fun x => t ⊆ hits x).card:ℝ) * θ^t.card := by
  classical
  calc
    _ = ∑ x ∈ U, (if t ⊆ hits x then θ^t.card else 0) := by
      apply sum_congr rfl
      intro x _
      by_cases hx : t ⊆ hits x
      · rw [if_pos hx]
        calc
          _ = ∏ _i ∈ t, θ := prod_congr rfl fun i hi => if_pos (hx hi)
          _ = _ := prod_const ..
      · rw [if_neg hx]
        obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp hx
        exact prod_eq_zero hi (if_neg hn)
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]

/-- An upper bound for a weighted hit moment directly from the errors of
the individual intersection counts. The observed events need not be
independent, and only intersections up to order 2m enter. -/
theorem weighted_hit_sieve_from_intersections (θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) 1) [DecidableEq ι] (U : Finset α)
    (s : Finset ι) (hits : α → Finset ι) (p : ι → ℝ) (err : Finset ι → ℝ) (m : ℕ)
    (hp : ∀ i ∈ s, p i ∈ Set.Icc (0:ℝ) 1)
    (hcount : ∀ t ⊆ s, t.card ≤ 2*m →
      |((U.filter fun x => t ⊆ hits x).card:ℝ) - (U.card:ℝ)*(∏ i ∈ t, p i)| ≤ err t) :
    (∑ x ∈ U, (1-θ)^(s.filter fun i => i ∈ hits x).card) ≤
      (U.card:ℝ) * (Real.exp (-(∑ i ∈ s, θ*p i)) +
        (∑ i ∈ s, θ*p i)^(2*m+1)/(2*m+1).factorial) +
      ∑ j ∈ range (2*m+1), θ^j * ∑ t ∈ s.powersetCard j, err t := by
  have hθ₀ := hθ.1
  let w (x : α) (i : ι) : ℝ := if i ∈ hits x then θ else 0
  let v (i : ι) : ℝ := θ*p i
  have hw (x : α) (_ : x ∈ U) (i : ι) (_ : i ∈ s) : w x i ∈ Set.Icc (0:ℝ) 1 := by
    unfold w; split
    · exact hθ
    · constructor <;> norm_num
  have hv (i : ι) (hi : i ∈ s) : v i ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := hp i hi
    exact ⟨mul_nonneg hθ.1 h₁, (mul_le_mul_of_nonneg_left h₂ hθ.1).trans (by simpa using hθ.2)⟩
  have hm (j : ℕ) (hj : j ≤ 2*m) :
      |(∑ x ∈ U, symmetricSum s (w x) j) - (U.card:ℝ)*symmetricSum s v j| ≤
        θ^j * ∑ t ∈ s.powersetCard j, err t := by
    unfold symmetricSum
    rw [sum_comm,mul_sum,← sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro t ht
    obtain ⟨hts,htj⟩ := mem_powersetCard.mp ht
    have hc := hcount t hts (htj ▸ hj)
    dsimp only [w,v]
    rw [weighted_intersection_moment,prod_mul_distrib,prod_const,htj]
    set a := ((U.filter fun x => t ⊆ hits x).card:ℝ)
    set b := (U.card:ℝ)
    set c := ∏ i ∈ t, p i
    rw [show a*θ^j-b*(θ^j*c) = θ^j*(a-b*c) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ θ^j)]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have h := finite_sieve_moment_bound U s w v _ m hw hv hm
  dsimp only [w,v] at h
  simpa only [weighted_hit_product] using h

/-- Multiplicative bounds on the errors for the separate intersections
give one explicit total error at every truncation order. -/
theorem weighted_total_intersection_error (θ : ℝ) (hθ : 0≤θ) (s : Finset ι) (e : ι → ℝ) (err : Finset ι → ℝ)
    (m : ℕ) (he : ∀ i ∈ s, 0 ≤ e i)
    (herr : ∀ t ⊆ s, t.card ≤ m → err t ≤ ∏ i ∈ t, e i) :
    (∑ j ∈ range (m+1), θ^j * ∑ t ∈ s.powersetCard j, err t) ≤
      (1 + ∑ i ∈ s, θ*e i)^m := by
  let v (i : ι) : ℝ := θ*e i
  let V : ℝ := ∑ i ∈ s, v i
  have hv := fun i (hi : i ∈ s) => mul_nonneg hθ (he i hi)
  have hV : 0 ≤ V := sum_nonneg hv
  have term (j : ℕ) (hj : j ≤ m) :
      θ^j * ∑ t ∈ s.powersetCard j, err t ≤ V^j := by
    calc
      _ ≤ symmetricSum s v j := by
        rw [mul_sum]
        apply sum_le_sum
        intro t ht
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
        dsimp [v]
        rw [prod_mul_distrib,prod_const,hc]
        exact mul_le_mul_of_nonneg_left (herr t hs (hc ▸ hj)) (by positivity)
      _ ≤ V^j / j.factorial := symmetricSum_le_power_div_factorial s v hv j
      _ ≤ V^j := div_le_self (pow_nonneg hV _) (by exact_mod_cast j.factorial_pos : (1:ℝ) ≤ j.factorial)
  have hgeom (n : ℕ) : (∑ j ∈ range (n+1), V^j) ≤ (1+V)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ V,pow_succ (1+V)]
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hV (by linarith : V ≤ 1+V) n) hV
      linarith only [ih,h]
  exact (sum_le_sum fun j hj => term j (by simpa only [mem_range,Nat.lt_succ_iff] using hj)).trans
    (hgeom m)

/-- Giving a hit weight one half converts its avoidance product exactly
to 2 raised to the negative number of hits. -/
theorem half_hit_product (s : Finset ι) (hit : ι → Prop) [DecidablePred hit] :
    (∏ i ∈ s, (1-(if hit i then (1/2:ℝ) else 0))) =
      (1/2:ℝ)^(s.filter hit).card := by
  simpa only [show 1-(1/2:ℝ)=1/2 by norm_num] using weighted_hit_product (1/2) s hit

/-- An upper bound for the half-hit moment directly from the errors of
the individual intersection counts. The observed events need not be
independent, and only intersections up to order 2m enter. -/
theorem half_hit_sieve_from_intersections [DecidableEq ι] (U : Finset α)
    (s : Finset ι) (hits : α → Finset ι) (p : ι → ℝ) (err : Finset ι → ℝ) (m : ℕ)
    (hp : ∀ i ∈ s, p i ∈ Set.Icc (0:ℝ) 1)
    (hcount : ∀ t ⊆ s, t.card ≤ 2*m →
      |((U.filter fun x => t ⊆ hits x).card:ℝ) - (U.card:ℝ)*(∏ i ∈ t, p i)| ≤ err t) :
    (∑ x ∈ U, (1/2:ℝ)^(s.filter fun i => i ∈ hits x).card) ≤
      (U.card:ℝ) * (Real.exp (-(∑ i ∈ s, (1/2:ℝ)*p i)) +
        (∑ i ∈ s, (1/2:ℝ)*p i)^(2*m+1)/(2*m+1).factorial) +
      ∑ j ∈ range (2*m+1), (1/2:ℝ)^j * ∑ t ∈ s.powersetCard j, err t := by
  simpa only [show 1-(1/2:ℝ)=1/2 by norm_num] using
    weighted_hit_sieve_from_intersections (1/2) (by constructor <;> norm_num)
      U s hits p err m hp hcount

/-- Multiplicative bounds on the errors for the separate intersections
give one explicit total error at every truncation order. -/
theorem total_intersection_error (s : Finset ι) (e : ι → ℝ) (err : Finset ι → ℝ)
    (m : ℕ) (he : ∀ i ∈ s, 0 ≤ e i)
    (herr : ∀ t ⊆ s, t.card ≤ m → err t ≤ ∏ i ∈ t, e i) :
    (∑ j ∈ range (m+1), (1/2:ℝ)^j * ∑ t ∈ s.powersetCard j, err t) ≤
      (1 + ∑ i ∈ s, (1/2:ℝ)*e i)^m :=
  weighted_total_intersection_error (1/2) (by norm_num) s e err m he herr

/-- The moment controls the number of observations with at most L hits. -/
theorem few_hits_le_moment (U : Finset α) (J : α → ℕ) (L : ℕ) :
    (((U.filter fun x => J x ≤ L).card:ℝ) * (1/2:ℝ)^L) ≤ ∑ x ∈ U, (1/2:ℝ)^(J x) := by
  calc
    _ = ∑ _x ∈ U.filter (fun x => J x ≤ L), (1/2:ℝ)^L := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ U.filter (fun x => J x ≤ L), (1/2:ℝ)^(J x) := by
      apply sum_le_sum
      intro x hx
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hx).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)

#print axioms weighted_bonferroni
#print axioms symmetricSum_le_power_div_factorial
#print axioms truncation_le_exp_add_tail
#print axioms finite_sieve_moment_bound
#print axioms half_hit_product
#print axioms half_hit_sieve_from_intersections
#print axioms total_intersection_error
#print axioms few_hits_le_moment

end ErdosStraus.FiniteSieve
