import ErdosStraus.ThirdShiftFamily
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic

namespace ErdosStraus

private def leastFour (v : Fin 4 → ℝ) : ℝ := min (min (v 0) (v 1)) (min (v 2) (v 3))

private lemma le_leastFour {v : Fin 4 → ℝ} {a : ℝ} : a ≤ leastFour v ↔ ∀ i, a ≤ v i := by
  simp only [leastFour, le_min_iff]
  constructor
  · rintro ⟨⟨h0,h1⟩,h2,h3⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨⟨h 0,h 1⟩,h 2,h 3⟩

private lemma leastFour_attained (v : Fin 4 → ℝ) : ∃ i, leastFour v = v i := by
  unfold leastFour
  rcases min_choice (min (v 0) (v 1)) (min (v 2) (v 3)) with h | h <;> rw [h]
  · rcases min_choice (v 0) (v 1) with h0 | h1
    exact ⟨0,h0⟩
    exact ⟨1,h1⟩
  · rcases min_choice (v 2) (v 3) with h2 | h3
    exact ⟨2,h2⟩
    exact ⟨3,h3⟩

/-- A continuous four-denominator identity for the quadratic slice, integral and positive
at one parameter, must have a denominator strictly between zero and one at the origin. -/
theorem quadratic_denominator_at_origin (f : Fin 4 → ℝ → ℝ) (hc : ∀ i, Continuous (f i))
    (hidentity : ∀ t : ℝ, 0 ≤ t → (∀ i, 0 < f i t) →
      ∑ i, 1 / f i t = 5 / (1 + 5*t^2))
    (b : ℝ) (hb : 0 ≤ b) (hsample : ∀ i, 1 ≤ f i b) :
    ∃ i, 0 < f i 0 ∧ f i 0 < 1 := by
  let m := fun t => leastFour (fun i => f i t)
  have hcont : Continuous m := ((hc 0).min (hc 1)).min ((hc 2).min (hc 3))
  have hm (t : ℝ) (i : Fin 4) : m t ≤ f i t := le_leastFour.mp le_rfl i
  have hpos : 0 < m 0 := by
    by_contra! hzero
    have hmb : 1 ≤ m b := le_leastFour.mpr hsample
    obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hb hcont.continuousOn
      (show (1/6 : ℝ) ∈ Set.Icc (m 0) (m b) from ⟨by linarith, by linarith⟩)
    have hp (i : Fin 4) : 0 < f i t := by linarith [hm t i]
    obtain ⟨i, hi⟩ := leastFour_attained (fun i => f i t)
    change m t = f i t at hi
    have hsum := Finset.single_le_sum (f := fun j => 1 / f j t)
      (fun j (_hj : j ∈ (Finset.univ : Finset (Fin 4))) => (one_div_pos.mpr (hp j)).le)
      (Finset.mem_univ i)
    change 1 / f i t ≤ ∑ j, 1 / f j t at hsum
    rw [← hi, heq, hidentity t ht.1 hp] at hsum
    have hupper : 5 / (1+5*t^2) ≤ (5:ℝ) := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [sq_nonneg t]
    norm_num at hsum
    linarith
  have hsmall : m 0 < 1 := by
    by_contra! hlarge
    have hsum : (∑ i, 1 / f i 0) ≤ ∑ _i : Fin 4, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact (div_le_iff₀ (hpos.trans_le (hm 0 i))).mpr (by linarith [hm 0 i])
    rw [hidentity 0 (le_refl _) (fun i => hpos.trans_le (hm 0 i))] at hsum
    norm_num at hsum
  obtain ⟨i, hi⟩ := leastFour_attained (fun i => f i 0)
  exact ⟨i, hi ▸ hpos, hi ▸ hsmall⟩

/-- Four rational-coefficient denominator polynomials, written with a common scale. -/
structure QuadraticFourTemplate where
  numerator : Fin 4 → Polynomial ℤ
  scale : ℕ
  scale_pos : 0 < scale

namespace QuadraticFourTemplate

noncomputable def value (F : QuadraticFourTemplate) (i : Fin 4) (t : ℝ) : ℝ :=
  ((F.numerator i).map (Int.castRingHom ℝ)).eval t / F.scale

/-- The symbolic identity is required only where all denominators are positive. -/
def Identity (F : QuadraticFourTemplate) : Prop :=
  ∀ t : ℝ, 0 ≤ t → (∀ i, 0 < F.value i t) → ∑ i, 1 / F.value i t = 5 / (1+5*t^2)

def IntegralAt (F : QuadraticFourTemplate) (x : ℕ) : Prop :=
  ∀ i, ∃ z : ℤ, 0 < z ∧ (F.numerator i).eval (x:ℤ) = F.scale*z

lemma value_int (F : QuadraticFourTemplate) (i : Fin 4) (z : ℤ) :
    F.value i (z:ℝ) = (↑((F.numerator i).eval z) : ℝ) / F.scale := by
  unfold value
  rw [Polynomial.eval_map]
  congr 1
  exact Polynomial.eval₂_at_apply (Int.castRingHom ℝ) z

/-- A fixed four-denominator polynomial identity cannot give positive integer
denominators at *any* multiple of its coefficient scale. -/
theorem fails_on_multiples (F : QuadraticFourTemplate) (hF : F.Identity) (x : ℕ)
    (hx : F.scale ∣ x) : ¬ F.IntegralAt x := by
  intro hxval
  have hscale : 0 < (F.scale : ℝ) := by exact_mod_cast F.scale_pos
  have his (i : Fin 4) : 1 ≤ F.value i (x:ℝ) := by
    obtain ⟨z,hz,he⟩ := hxval i
    have h := F.value_int i (x:ℤ)
    simp only [Int.cast_natCast] at h
    rw [h,he]
    push_cast
    have hz1 : 1 ≤ (z:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ z by omega)
    exact (le_div_iff₀ hscale).mpr (by nlinarith [mul_nonneg hscale.le (sub_nonneg.mpr hz1)])
  obtain ⟨i,hpos,hlt⟩ := quadratic_denominator_at_origin F.value
    (fun i => ((F.numerator i).map (Int.castRingHom ℝ)).continuous.div_const _) hF
    (x:ℝ) (by positivity) his
  have hp := Polynomial.sub_dvd_eval_sub (x:ℤ) 0 (F.numerator i)
  simp only [sub_zero] at hp
  have hdx : (F.scale : ℤ) ∣ (x:ℤ) := by exact_mod_cast hx
  obtain ⟨z,_,hz⟩ := hxval i
  have hdiv : (F.scale : ℤ) ∣ (F.numerator i).eval 0 := by
    have hd₁ : (F.scale : ℤ) ∣ (F.numerator i).eval x := ⟨z,hz⟩
    convert dvd_sub hd₁ (hdx.trans hp) using 1
    ring
  obtain ⟨k,hk⟩ := hdiv
  have hv := F.value_int i 0
  simp only [Int.cast_zero] at hv
  rw [hv,hk] at hpos hlt
  push_cast at hpos hlt
  have heq : (F.scale : ℝ) * k / F.scale = k := by field_simp
  rw [heq] at hpos hlt
  have h0 : (0:ℤ) < k := by exact_mod_cast hpos
  have h1 : k < (1:ℤ) := by exact_mod_cast hlt
  omega

def WorksAt (F : QuadraticFourTemplate) (x : ℕ) : Prop :=
  F.IntegralAt x ∧ ∑ i, 1 / F.value i x = 5 / (1+5*(x:ℝ)^2)

private noncomputable def errorPolynomial (F : QuadraticFourTemplate) : Polynomial ℝ :=
  let d := fun i => (F.numerator i).map (Int.castRingHom ℝ) * Polynomial.C (F.scale:ℝ)⁻¹
  (1 + 5*Polynomial.X^2) * (d 1*d 2*d 3 + d 0*d 2*d 3 + d 0*d 1*d 3 + d 0*d 1*d 2) -
    5*d 0*d 1*d 2*d 3

private lemma error_root_iff (F : QuadraticFourTemplate) (t : ℝ) (hp : ∀ i, 0 < F.value i t) :
    F.errorPolynomial.IsRoot t ↔ ∑ i, 1 / F.value i t = 5 / (1+5*t^2) := by
  have hvalue (i : Fin 4) : ((F.numerator i).map (Int.castRingHom ℝ)).eval t * (F.scale:ℝ)⁻¹ =
      F.value i t := (div_eq_mul_inv _ _).symm
  change F.errorPolynomial.eval t = 0 ↔ _
  simp only [errorPolynomial, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.eval_C, hvalue, Fin.sum_univ_four, sub_eq_zero]
  have ht : 0 < 1+5*t^2 := by positivity
  field_simp [(hp 0).ne', (hp 1).ne', (hp 2).ne', (hp 3).ne', ht.ne']

/-- Even without assuming a symbolic identity, only finitely many multiples of the
coefficient scale can give a four-term solution from this tuple of polynomials. -/
theorem eventually_fails_on_multiples (F : QuadraticFourTemplate) :
    ∃ B : ℕ, ∀ x : ℕ, B < x → F.scale ∣ x → ¬ F.WorksAt x := by
  by_cases he : F.errorPolynomial = 0
  · have hF : F.Identity := by
      intro t _ hp
      apply (F.error_root_iff t hp).mp
      simp [he]
    exact ⟨0,fun x _ hd h => F.fails_on_multiples hF x hd h.1⟩
  · obtain ⟨bound,hbound⟩ := F.errorPolynomial.exists_max_root he
    obtain ⟨B,hB⟩ := exists_nat_gt bound
    refine ⟨B,?_⟩
    rintro x hx _ ⟨hint,hsum⟩
    have hp (i : Fin 4) : 0 < F.value i x := by
      obtain ⟨z,hz,heval⟩ := hint i
      have h := F.value_int i (x:ℤ)
      simp only [Int.cast_natCast] at h
      rw [h,heval]
      push_cast
      have hscale : 0 < (F.scale:ℝ) := by exact_mod_cast F.scale_pos
      have hz' : 0 < (z:ℝ) := by exact_mod_cast hz
      positivity
    have := hbound x ((F.error_root_iff x hp).mpr hsum)
    have hx' : (B:ℝ) < x := by exact_mod_cast hx
    linarith

end QuadraticFourTemplate

/-- Every finite menu of four-denominator polynomial formulas misses arbitrarily large
solvable parameters, in every prescribed class `x = 0 (mod M)`. Both earlier cofactor
tests fail there, while a three-term representation still exists. -/
theorem solvable_outside_polynomial_menu {k : ℕ} (F : Fin k → QuadraticFourTemplate)
    (M L : ℕ) (hM : 0 < M) :
    ∃ x : ℕ, L < x ∧ M ∣ x ∧ BothShiftsAvoidThree (1+5*x^2) ∧
      Egyptian 5 (1+5*x^2) 3 ∧ Egyptian 5 (1+5*x^2) 4 ∧
      Egyptian 6 (1+5*x^2) 5 ∧ ∀ i, ¬ (F i).WorksAt x := by
  classical
  choose B hB using fun i => (F i).eventually_fails_on_multiples
  let D := ∏ i, (F i).scale
  have hD : 0 < D := Finset.prod_pos (fun i _ => (F i).scale_pos)
  obtain ⟨r,a,hr,_,hfamily⟩ := third_shift_family_in_every_progression (M*D) (Nat.mul_pos hM hD)
  let j := L + Finset.univ.sup B + 1
  let x := (M*D)*(a+r*j)
  have hjx : j ≤ x := by
    have h1 := Nat.mul_le_mul_right j hr.one_lt.le
    have h2 := Nat.mul_le_mul_right (a+r*j) (Nat.mul_pos hM hD)
    dsimp [x]; omega
  obtain ⟨_,havoid,_,h3,h4,h5⟩ := hfamily j
  refine ⟨x,by dsimp [j] at hjx; omega,?_,havoid,h3,h4,h5,?_⟩
  · exact (dvd_mul_right M D).trans (dvd_mul_right (M*D) (a+r*j))
  · intro i
    have hi := Finset.le_sup (f := B) (Finset.mem_univ i)
    have hd : (F i).scale ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact hB i x (by dsimp [j] at hjx; omega)
      (hd.trans ((dvd_mul_left D M).trans (dvd_mul_right (M*D) (a+r*j))))

open Filter Topology

/-- A success using the proposed denominators `d`. -/
def QuadraticFourWorksAt (d : Fin 4 → ℕ → ℝ) (x : ℕ) : Prop :=
  (∀ i, ∃ z : ℤ, 0 < z ∧ d i x = z) ∧ ∑ i, 1 / d i x = 5 / (1+5*(x:ℝ)^2)

/-- For large integer inputs, a vanishing perturbation of a fixed rational-coefficient
polynomial cannot turn a nonintegral value into an integer. -/
theorem QuadraticFourTemplate.eventually_perturbation_rigid (F : QuadraticFourTemplate)
    (e : Fin 4 → ℕ → ℝ) (he : ∀ i, Tendsto (e i) atTop (𝓝 0)) :
    ∀ᶠ x in atTop, QuadraticFourWorksAt (fun i n => F.value i n + e i n) x → F.WorksAt x := by
  have hscale : 0 < (F.scale : ℝ) := by exact_mod_cast F.scale_pos
  have hall : ∀ᶠ x in atTop, ∀ i, |e i x| < 1 / F.scale := by
    refine eventually_all.mpr fun i => ?_
    simpa only [Real.dist_eq,sub_zero] using
      (Metric.tendsto_nhds.mp (he i) _ (one_div_pos.mpr hscale))
  filter_upwards [hall] with x hx
  rintro ⟨hint,hsum⟩
  have hboth (i : Fin 4) : (∃ z : ℤ, 0 < z ∧ (F.numerator i).eval (x:ℤ) = F.scale*z) ∧
      e i x = 0 := by
    obtain ⟨z,hz,hval⟩ := hint i
    change F.value i x + e i x = z at hval
    have h := F.value_int i (x:ℤ)
    simp only [Int.cast_natCast] at h
    rw [h] at hval
    let delta : ℤ := F.scale*z - (F.numerator i).eval (x:ℤ)
    have heq : (delta:ℝ) = e i x * F.scale := by
      dsimp [delta]; push_cast
      field_simp [hscale.ne'] at hval
      nlinarith only [hval]
    have hbound : |(delta:ℝ)| < 1 := by
      rw [heq,abs_mul,abs_of_pos hscale]
      exact (lt_div_iff₀ hscale).mp (hx i)
    have hz' : delta = 0 := by
      have hl : (-1:ℝ) < delta := (abs_lt.mp hbound).1
      have hu : (delta:ℝ) < 1 := (abs_lt.mp hbound).2
      have hl' : (-1:ℤ) < delta := by exact_mod_cast hl
      have hu' : delta < (1:ℤ) := by exact_mod_cast hu
      omega
    refine ⟨⟨z,hz,(sub_eq_zero.mp hz').symm⟩,?_⟩
    rw [hz',Int.cast_zero] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_right hscale.ne'
  refine ⟨fun i => (hboth i).1,?_⟩
  simpa only [fun i => (hboth i).2,add_zero] using hsum

/-- Finite menus still miss solvable parameters after arbitrary errors tending to zero
are added to their denominator polynomials. Proper rational-function tails are one case. -/
theorem solvable_outside_perturbed_menu {k : ℕ} (F : Fin k → QuadraticFourTemplate)
    (e : Fin k → Fin 4 → ℕ → ℝ) (he : ∀ a i, Tendsto (e a i) atTop (𝓝 0))
    (M L : ℕ) (hM : 0 < M) :
    ∃ x : ℕ, L < x ∧ M ∣ x ∧ BothShiftsAvoidThree (1+5*x^2) ∧
      Egyptian 5 (1+5*x^2) 3 ∧ Egyptian 5 (1+5*x^2) 4 ∧ Egyptian 6 (1+5*x^2) 5 ∧
      ∀ a, ¬ QuadraticFourWorksAt (fun i n => (F a).value i n + e a i n) x := by
  have hall : ∀ᶠ x in atTop, ∀ a, QuadraticFourWorksAt
      (fun i n => (F a).value i n + e a i n) x → (F a).WorksAt x :=
    eventually_all.mpr (fun a => (F a).eventually_perturbation_rigid (e a) (he a))
  obtain ⟨B,hB⟩ := eventually_atTop.mp hall
  obtain ⟨x,hx,hM',ha,h3,h4,h5,hmiss⟩ := solvable_outside_polynomial_menu F M (max L B) hM
  exact ⟨x,(le_max_left ..).trans_lt hx,hM',ha,h3,h4,h5,
    fun a ha => hmiss a (hB x ((le_max_right ..).trans hx.le) a ha)⟩

/-- Rational denominators in polynomial-division form. The polynomial part has rational
coefficients; any proper rational tail with real coefficients is allowed. -/
theorem solvable_outside_rational_menu {k : ℕ} (F : Fin k → QuadraticFourTemplate)
    (r q : Fin k → Fin 4 → Polynomial ℝ) (hdeg : ∀ a i, (r a i).degree < (q a i).degree)
    (M L : ℕ) (hM : 0 < M) :
    ∃ x : ℕ, L < x ∧ M ∣ x ∧ BothShiftsAvoidThree (1+5*x^2) ∧
      Egyptian 5 (1+5*x^2) 3 ∧ Egyptian 5 (1+5*x^2) 4 ∧ Egyptian 6 (1+5*x^2) 5 ∧
      ∀ a, ¬ QuadraticFourWorksAt
        (fun i n => (F a).value i n + (r a i).eval (n:ℝ) / (q a i).eval (n:ℝ)) x := by
  apply solvable_outside_perturbed_menu F _ _ M L hM
  exact fun a i => ((r a i).div_tendsto_zero_of_degree_lt (q a i) (hdeg a i)).comp
    tendsto_natCast_atTop_atTop

/-- The missed parameters contain every sufficiently large multiple of one integer D.
In particular the exceptional set for any fixed finite menu has positive lower density. -/
theorem progression_eventually_outside_menu {k : ℕ} (F : Fin k → QuadraticFourTemplate)
    (e : Fin k → Fin 4 → ℕ → ℝ) (he : ∀ a i, Tendsto (e a i) atTop (𝓝 0))
    (M : ℕ) (hM : 0 < M) : ∃ D : ℕ, 0 < D ∧ M ∣ D ∧
      ∀ᶠ j in atTop, ∀ a, ¬ QuadraticFourWorksAt
        (fun i n => (F a).value i n + e a i n) (D*j) := by
  classical
  let D := M * ∏ a, (F a).scale
  have hD : 0 < D := Nat.mul_pos hM (Finset.prod_pos (fun a _ => (F a).scale_pos))
  refine ⟨D,hD,dvd_mul_right _ _,eventually_all.mpr fun a => ?_⟩
  obtain ⟨B,hB⟩ := (F a).eventually_fails_on_multiples
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((F a).eventually_perturbation_rigid (e a) (he a))
  apply eventually_atTop.mpr
  refine ⟨max B K + 1,fun j hj h => ?_⟩
  have hjD : j ≤ D*j := by simpa using Nat.mul_le_mul_right j hD
  have hd : (F a).scale ∣ D*j := (Finset.dvd_prod_of_mem _ (Finset.mem_univ a)).trans
    ((dvd_mul_left (∏ a, (F a).scale) M).trans (dvd_mul_right D j))
  exact hB _ (by omega) hd (hK _ (by omega) h)

#print axioms quadratic_denominator_at_origin
#print axioms QuadraticFourTemplate.fails_on_multiples
#print axioms QuadraticFourTemplate.eventually_fails_on_multiples
#print axioms solvable_outside_polynomial_menu
#print axioms solvable_outside_perturbed_menu
#print axioms solvable_outside_rational_menu
#print axioms progression_eventually_outside_menu

end ErdosStraus
