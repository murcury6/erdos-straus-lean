import ErdosStraus.PrimePositionAnyPowerCounts
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace ErdosStraus.PrimePositionBlindSlopeTest

open Finset Polynomial PrimePositionUniformSlopes PrimePositionBiasCylinder
open PrimePositionRowSpectrum PrimePositionObservedSpectrum

private theorem chord {u v : ℝ} (hu : 0<u) (huv : u<v) (z : ℂ) :
    ‖1+(u:ℂ)*z‖ ≤ (1-u/v)+(u/v)*‖1+(v:ℂ)*z‖ := by
  have hv := hu.trans huv
  let t := u/v
  have ht : 0≤t := (div_pos hu hv).le
  have ht' : t≤1 := (div_le_one hv).mpr huv.le
  have eq : (1+(u:ℂ)*z) = ((1-t:ℝ):ℂ)+(t:ℂ)*(1+(v:ℂ)*z) := by
    dsimp [t]
    push_cast
    have vz : (v:ℂ)≠0 := by exact_mod_cast hv.ne'
    field_simp [vz]
    ring
  rw [eq]
  calc
    _ ≤ ‖((1-t:ℝ):ℂ)‖ + ‖(t:ℂ)*(1+(v:ℂ)*z)‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul,Complex.norm_real,Complex.norm_real,
                       Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤1-t),
                       abs_of_nonneg ht]

private theorem unique_point {u v c : ℝ} {z : ℂ} (hu : 0<u) (huv : u<v)
    (eu : ‖1+(u:ℂ)*z‖=1+c*u) (ev : ‖1+(v:ℂ)*z‖=1+c*v) : z=(c:ℂ) := by
  have linear {k : ℝ} (hk : 0<k) (eq : ‖1+(k:ℂ)*z‖=1+c*k) :
      2*z.re+k*(z.re^2+z.im^2)=2*c+k*c^2 := by
    have sq := congrArg (fun a : ℝ => a^2) eq
    dsimp only at sq
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at sq
    simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] at sq
    apply mul_left_cancel₀ hk.ne'
    linarith only [sq]
  have eu' := linear hu eu
  have ev' := linear (hu.trans huv) ev
  have eq : z.re^2+z.im^2=c^2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr huv.ne)
    linarith only [eu',ev']
  rw [eq] at eu'
  have re : z.re=c := by linarith
  rw [re] at eq
  apply Complex.ext
  · exact re
  · change z.im=0
    nlinarith

/-- For nonnegative slopes, even a complex common root of the two power
equations must coincide with every slope. -/
theorem common_root_rigid {ι : Type*} (S : Finset ι) (ne : S.Nonempty) (f : ι→ℝ)
    (hf : ∀ q∈S,0≤f q) {u v : ℝ} (hu : 0<u) (huv : u<v) (z : ℂ)
    (hu' : (1+(u:ℂ)*z)^S.card = ((∏ q∈S,(1+f q*u):ℝ):ℂ))
    (hv' : (1+(v:ℂ)*z)^S.card = ((∏ q∈S,(1+f q*v):ℝ):ℂ)) :
    ∀ q∈S,z=(f q:ℂ) := by
  have hv := hu.trans huv
  have card := card_pos.mpr ne
  have bound {k : ℝ} (hk : 0<k) : 1≤∏ q∈S,(1+f q*k) :=
    by
      calc 1 = ∏ _q∈S,(1:ℝ) := by simp
           _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) (fun q hq => by have := mul_nonneg (hf q hq) hk.le; linarith)
  have value {k : ℝ} (hk : 0<k)
      (h : (1+(k:ℂ)*z)^S.card=((∏ q∈S,(1+f q*k):ℝ):ℂ)) :
      ‖1+(k:ℂ)*z‖^S.card=∏ q∈S,(1+f q*k) := by
    have b := bound hk
    simpa only [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith :
      0≤∏ q∈S,(1+f q*k))] using congrArg norm h
  have eu := value hu hu'
  have ev := value hv hv'
  have lower : 1≤‖1+(v:ℂ)*z‖ := by
    by_contra! h
    have hh := pow_lt_one₀ (norm_nonneg _) h card.ne'
    rw [ev] at hh
    exact hh.not_ge (bound hv)
  let c := (‖1+(v:ℂ)*z‖-1)/v
  have hc : 0≤c := div_nonneg (by linarith) hv.le
  have cv : ‖1+(v:ℂ)*z‖=1+c*v := by dsimp [c]; field_simp; ring
  have earlier := earlier_product S f hc hu huv hf (by rw [←cv,ev])
  have uBound := chord hu huv z
  rw [cv] at uBound
  have cv' : 1-u/v+u/v*(1+c*v)=1+c*u := by field_simp; ring
  rw [cv'] at uBound
  have cu : ‖1+(u:ℂ)*z‖=1+c*u := by
    apply le_antisymm uBound
    by_contra! bad
    have pos : 0≤1+c*u := by positivity
    have l := pow_lt_pow_left₀ bad (norm_nonneg _) card.ne'
    rw [eu] at l
    exact l.not_ge earlier.1
  have all := earlier.2.mp (by rw [←cu,eu])
  intro q hq
  rw [all q hq]
  exact unique_point hu huv cu cv

/-- One observed rational value gives one polynomial in the unknown slope. -/
noncomputable def probe (d k : ℕ) (value : ℚ) : ℚ[X] :=
  (1+C (k:ℚ)*X)^d-C value

private theorem probe_root (d k : ℕ) (a : ℚ) (z : ℂ) :
    aeval z (probe d k a)=0 ↔ (1+(k:ℂ)*z)^d=(a:ℂ) := by
  simp [probe,sub_eq_zero]

private theorem readout_cast (r x k : ℕ) :
    (readout r x k:ℝ)=∏ q∈splitSupport r,(1+(localSlope (r.factorization q)
      (x.factorization q):ℝ)*(k:ℝ)) := by rw [readout_prod]; push_cast; rfl

private theorem coprime_iff_no_root (P Q : ℚ[X]) :
    ¬IsCoprime P Q ↔ ∃ z : ℂ, aeval z P=0 ∧ aeval z Q=0 := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ P Q]
  push_neg
  rfl

/-- A root-free test involving rational polynomials in the two readings alone. -/
noncomputable def blindGCD (d i j : ℕ) (U V : ℚ) : ℚ[X] := gcd (probe d i U) (probe d j V)

private theorem gcd_unit (P Q : ℚ[X]) : gcd P Q=1 ↔ IsCoprime P Q := by
  rw [←gcd_isUnit_iff,←normalize_eq_one,_root_.normalize_gcd]

private theorem common_probe_root (r x i j : ℕ) (ne : (splitSupport r).Nonempty)
    (hi : 0 < i) (hij : i < j) (z : ℂ)
    (hu : aeval z (probe (splitSupport r).card i (readout r x i))=0)
    (hv : aeval z (probe (splitSupport r).card j (readout r x j))=0) :
    ∀ q∈splitSupport r,z=((localSlope (r.factorization q) (x.factorization q):ℝ):ℂ) := by
  have cvt (k : ℕ) : (readout r x k:ℂ)=
        ((∏ q∈splitSupport r,(1+(localSlope (r.factorization q)
          (x.factorization q):ℝ)*(k:ℝ)):ℝ):ℂ) := by rw [←readout_cast]; norm_cast
  exact common_root_rigid (splitSupport r) ne
      (fun q => (localSlope (r.factorization q) (x.factorization q):ℝ))
      (fun q _ => by dsimp [localSlope]; positivity)
      (show 0<(i:ℝ) by exact_mod_cast hi) (show (i:ℝ)<j by exact_mod_cast hij) z
      (by simpa [←cvt] using (probe_root _ _ _ z).mp hu)
      (by simpa [←cvt] using (probe_root _ _ _ z).mp hv)

theorem blind_test_iff (r x i j : ℕ) (ne : (splitSupport r).Nonempty)
    (hi : 0 < i) (hij : i < j) :
    blindGCD (splitSupport r).card i j (readout r x i) (readout r x j)≠1 ↔
    ∃ c : ℚ, ∀ q∈splitSupport r, localSlope (r.factorization q) (x.factorization q)=c := by
  rw [blindGCD,ne_eq,gcd_unit,coprime_iff_no_root]
  constructor
  · rintro ⟨z,hu,hv⟩
    have H := common_probe_root r x i j ne hi hij z hu hv
    obtain ⟨q,hq⟩ := ne
    refine ⟨localSlope (r.factorization q) (x.factorization q),fun k hk => ?_⟩
    exact_mod_cast (H k hk).symm.trans (H q hq)
  · rintro ⟨c,all⟩
    refine ⟨c,(probe_root _ _ _ _).mpr ?_,(probe_root _ _ _ _).mpr ?_⟩
    all_goals rw [readout_of_uniform _ _ _ all]; push_cast; ring

theorem blind_observations_iff {r N p x t i j : ℕ} (row : Row t r N p x)
    (ne : (splitSupport r).Nonempty) (hi : 0 < i) (hij : i < j) (hj : j≤N) :
    blindGCD (splitSupport r).card i j (observed r N p x i) (observed r N p x j)≠1 ↔
    ∃ c : ℚ, ∀ q∈splitSupport r, localSlope (r.factorization q) (x.factorization q)=c := by
  rw [observed_eq_readout row (by omega : i≤N),observed_eq_readout row hj]
  exact blind_test_iff _ _ _ _ ne hi hij

theorem gcd_of_uniform (r x i j : ℕ) (ne : (splitSupport r).Nonempty)
    (hi : 0 < i) (hij : i < j) (c : ℚ)
    (all : ∀ q∈splitSupport r,localSlope (r.factorization q) (x.factorization q)=c) :
    blindGCD (splitSupport r).card i j (readout r x i) (readout r x j)=X-C c := by
  let d := (splitSupport r).card
  let P := fun k => probe d k (readout r x k)
  have card : 0<d := card_pos.mpr ne
  obtain ⟨q₀,h₀⟩ := ne
  have nonneg : 0≤c := by rw [←all q₀ h₀]; dsimp [localSlope]; positivity
  have root (k : ℕ) : (P k).IsRoot c := by
    simp [P,IsRoot,probe,d,readout_of_uniform _ _ _ all,mul_comm c]
  obtain ⟨A,a⟩ := dvd_iff_isRoot.mpr (root i)
  obtain ⟨B,b⟩ := dvd_iff_isRoot.mpr (root j)
  have cop : IsCoprime A B := by
    by_contra fail
    obtain ⟨z,ea,eb⟩ := (coprime_iff_no_root A B).mp fail
    have roots := common_probe_root r x i j ⟨q₀,h₀⟩ hi hij z
      (show aeval z (P i)=0 by rw [a,map_mul,ea,mul_zero])
      (show aeval z (P j)=0 by rw [b,map_mul,eb,mul_zero])
    have zc : z=(c:ℂ) := by simpa [all q₀ h₀] using roots q₀ h₀
    subst z
    have zA : A.eval c=0 := by
      change aeval (algebraMap ℚ ℂ c) A=0 at ea
      rw [aeval_algebraMap_apply_eq_algebraMap_eval] at ea
      exact (algebraMap ℚ ℂ).injective (by simpa only [map_zero] using ea)
    have derivative : ((P i).derivative.eval c)≠0 := by
      have pn : 1+(i:ℚ)*c≠0 := by positivity
      simp [P,probe,derivative_pow,card.ne',hi.ne',pn]
    apply derivative
    rw [a,derivative_mul]
    simp [zA]
  change gcd (P i) (P j)=_
  rw [a,b,_root_.gcd_mul_left,(gcd_unit A B).mpr cop,mul_one,(monic_X_sub_C c).normalize_eq_self]

/-- When the gcd accepts the row, its constant coefficient recovers
the common rational slope from the two inputs alone. -/
theorem decode_slope {r x i j : ℕ} (ne : (splitSupport r).Nonempty)
    (hi : 0 < i) (hij : i < j)
    (accept : blindGCD (splitSupport r).card i j (readout r x i) (readout r x j)≠1) :
    ∀ q∈splitSupport r, localSlope (r.factorization q) (x.factorization q)=
      -(blindGCD (splitSupport r).card i j (readout r x i) (readout r x j)).coeff 0 := by
  obtain ⟨c,h⟩ := (blind_test_iff r x i j ne hi hij).mp accept
  rw [gcd_of_uniform r x i j ne hi hij c h]
  simpa using h

/-- At gap three, the two observed discrepancies supply a polynomial
whose constant coefficient predicts both individual counts at every position. -/
theorem predict_counts {r N p x i j : ℕ} (rc : r%3=1) (split : ∀ q∈r.primeFactors,q%3=1)
    (hp : p.Prime) (big : 3<p) (pc : p%3=2) (edge : (4*r^N)*x=p+3)
    (ne : (splitSupport r).Nonempty) (hi : 0 < i) (hij : i < j) (hj : j≤N) :
    let G := blindGCD (splitSupport r).card i j (observed r N p x i) (observed r N p x j)
    G≠1 → ∀ k≤N, PrimePositionAnyPowerCounts.scales r N p x k
      ((1-G.coeff 0*k)^(splitSupport r).card) := by
  let row := gap_three_row rc pc edge hp big
  dsimp only
  rw [observed_eq_readout row (by omega : i≤N),observed_eq_readout row hj]
  intro accepted k hk
  have h := decode_slope ne hi hij accepted
  apply (PrimePositionAnyPowerCounts.scales_iff_observed (t:=0) rc split pc hp big edge
    (fun _ lt => by omega) hk _).mpr
  rw [observed_eq_readout row hk,readout_of_uniform _ _ _ h]
  ring

#print axioms predict_counts
#print axioms gcd_of_uniform
#print axioms decode_slope
#print axioms common_root_rigid
#print axioms blind_test_iff
#print axioms blind_observations_iff

end ErdosStraus.PrimePositionBlindSlopeTest
