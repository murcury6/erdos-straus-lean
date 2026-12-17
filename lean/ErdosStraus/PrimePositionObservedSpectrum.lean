import ErdosStraus.PrimePositionRowSamples
import ErdosStraus.PrimePositionLabelRecovery
import ErdosStraus.PrimePositionUniformSlopes

namespace ErdosStraus.PrimePositionObservedSpectrum

open Finset Filter PrimeDensityDiagonal PrimePositionBiasCylinder PrimePositionBiasProgression
open PrimePositionBiasTransfer PrimePositionRowSamples PrimePositionRowSpectrum
open PrimePositionThreeExact PrimePositionThreePowerTower
open scoped Topology Classical

/-- The observed rational ratio at a position, computed directly from
the two completion counts at that position and the corresponding endpoint. -/
noncomputable def observed (r N p x i : ℕ) : ℚ :=
  (rowEntry r N p x i:ℚ)/(rowEntry r N p x 0:ℚ)

/-- The endpoint and tower hypotheses under which actual count observations
are represented by the normalized Euler factors. -/
structure Row (t r N p x : ℕ) : Prop where
  multiplier : r%3=1
  branch : p%3=2
  endpoint : (4*r^N)*x=p+gap t
  law : towerLaw t 4 r N p

/-- At gap three every admissible endpoint above three satisfies the tower law. -/
theorem gap_three_row {r N p x : ℕ} (rc : r%3=1) (pc : p%3=2)
    (edge : (4*r^N)*x=p+3) (hp : p.Prime) (big : 3<p) : Row 0 r N p x :=
  ⟨rc,pc,edge,gap_three_tower (by decide) (by omega) hp big⟩

/-- Every fixed higher gap has only a zero-density set of prime endpoints
where the observation hypotheses can fail. -/
theorem row_exception_density (t r N : ℕ) (rc : r%3=1) :
    Tendsto (primeShare (fun p => p.Prime ∧ p%3=2 ∧
      ∃ x : ℕ, (4*r^N)*x=p+gap t ∧ ¬Row t r N p x)) atTop (𝓝 0) := by
  apply zero_of_eventually_imp _ (tower_density_zero t 4 r N (by decide) (by omega))
  apply Eventually.of_forall
  rintro p ⟨hp,pc,x,e,fail⟩
  exact ⟨hp,fun law => fail ⟨rc,pc,e,law⟩⟩

/-- A normalized actual discrepancy agrees with the rational readout at
every observed index, including cases where their ratio is nonintegral. -/
theorem observed_eq_readout {t r N p x i : ℕ} (R : Row t r N p x) (hi : i≤N) :
    observed r N p x i=readout r x i := by
  have obs := observed_ratio R.multiplier R.branch R.endpoint R.law
  have w : 0<weight r x := by rw [weight_eq]; apply prod_pos; intro _ _; split <;> omega
  have wZ : (0:ℤ)<weight r x := by exact_mod_cast w
  have ev := (obs.2 0 (Nat.zero_le _) 1).mp (by simp)
  simp only [Nat.cast_zero,one_mul] at ev
  have val (j : ℕ) (hj : j≤N) :
      (weight r x:ℤ)*((3:ℤ)^t*rowEntry r N p x j) =
        (threeBias x:ℤ)*(towerPolynomial r x).eval (j:ℤ) := by
    simpa [rowEntry,orientation,orientedCount,R.branch,class_four R.multiplier]
      using R.law x R.endpoint j hj
  have anchor : (3:ℤ)^t*rowEntry r N p x 0=threeBias x := by
    apply mul_left_cancel₀ wZ.ne'
    simpa [ev,mul_comm] using val 0 (Nat.zero_le _)
  have cross : rowEntry r N p x i*(weight r x:ℤ) =
      (towerPolynomial r x).eval (i:ℤ)*rowEntry r N p x 0 := by
    apply mul_left_cancel₀ (show (3:ℤ)^t≠0 by positivity)
    calc
      (3:ℤ)^t*(rowEntry r N p x i*(weight r x:ℤ)) =
          (weight r x:ℤ)*((3:ℤ)^t*rowEntry r N p x i) := by ring
      _ = (threeBias x:ℤ)*(towerPolynomial r x).eval (i:ℤ) := val i hi
      _ = _ := by rw [←anchor]; ring
  unfold observed readout
  apply (div_eq_div_iff (show (rowEntry r N p x 0:ℚ)≠0 by exact_mod_cast obs.1.ne')
    (by exact_mod_cast w.ne' : (weight r x:ℚ)≠0)).mpr
  exact_mod_cast cross

/-- Direct interpolation of the first d measured discrepancy ratios
recovers the multiset of prime slopes as the roots of a rational polynomial. -/
theorem roots_of_observations {t r N p x : ℕ} (R : Row t r N p x)
    (length : (splitSupport r).card≤N) :
    (reconstruction (splitSupport r).card (observed r N p x)).roots=spectrum r x := by
  rw [←roots_reconstruction]
  apply congrArg Polynomial.roots
  unfold reconstruction
  dsimp only
  apply congrArg (Polynomial.X^(splitSupport r).card + ·)
  apply Lagrange.interpolate_eq_of_values_eq_on
  intro j hj
  have mem := mem_range.mp hj
  rw [observed_eq_readout R (by omega)]

/-- Two observed rows of the same degree have equal spectra if and only
if their first d normalized discrepancies agree, allowing different gaps,
prime denominators, tower lengths, and multipliers. -/
theorem observations_iff_spectrum {t u r s N M p p' x y : ℕ}
    (R : Row t r N p x) (S : Row u s M p' y)
    (degree : (splitSupport r).card=(splitSupport s).card)
    (lenR : (splitSupport r).card≤N) (lenS : (splitSupport s).card≤M) :
    (∀ j<(splitSupport r).card, observed r N p x (j+1)=observed s M p' y (j+1)) ↔
      spectrum r x=spectrum s y := by
  rw [←readouts_iff_spectrum r x s y degree]
  exact forall_congr' fun j => forall_congr' fun hj => by
    rw [observed_eq_readout R (by omega),observed_eq_readout S (by omega)]

/-- Distinct dyadic tags on a fixed multiplier turn equally observed rows
into equal labelled endpoint valuations, and conversely. -/
theorem observations_iff_labels {t u r N M p p' x y : ℕ} (R : Row t r N p x)
    (S : Row u r M p' y) (lenR : (splitSupport r).card≤N) (lenS : (splitSupport r).card≤M)
    (tags : Set.InjOn (fun q => (r.factorization q).factorization 2) (splitSupport r:Set ℕ)) :
    (∀ j<(splitSupport r).card, observed r N p x (j+1)=observed r M p' y (j+1)) ↔
      ∀ q∈splitSupport r,x.factorization q=y.factorization q := by
  rw [observations_iff_spectrum R S rfl lenR lenS]
  constructor
  · intro spec
    exact PrimePositionLabelRecovery.readouts_recover_labels r x y tags
      ((readouts_iff_spectrum r x r y rfl).mpr spec)
  · intro eq
    exact Multiset.map_congr rfl (fun q hq => by rw [eq q hq])

/-- Two actual count measurements at arbitrary positive indices determine
whether all the local Euler factors have the same prescribed slope. -/
theorem two_observations_uniform {t r N p x i j : ℕ} (R : Row t r N p x)
    {c : ℚ} (hc : 0 ≤ c) (hi : 0 < i) (hij : i < j) (hj : j ≤ N) :
    (observed r N p x i=(1+c*i)^(splitSupport r).card ∧
      observed r N p x j=(1+c*j)^(splitSupport r).card) ↔
      ∀ q∈splitSupport r,localSlope (r.factorization q) (x.factorization q)=c := by
  rw [observed_eq_readout R (by omega : i≤N),observed_eq_readout R hj]
  exact PrimePositionUniformSlopes.two_readouts_iff r x i j hc hi hij

private theorem readout_as_sample (r x i : ℕ) :
    readout r x i=PrimePositionLabelRecovery.sample (splitSupport r)
      (r.factorization ·) (x.factorization ·) (i:ℚ) := by
  rw [readout_prod]
  apply prod_congr rfl
  intro q _
  dsimp [localSlope]
  ring

/-- A repeated dyadic tag makes labelled recovery impossible from complete
observed rows. At each fixed height and gap, two disjoint prime families
of positive relative density have different labelled valuations and
identical normalized count discrepancies at every position. -/
theorem positive_density_observed_collision {t r N q q' : ℕ} (rc : r%3=1) (en : 0<N)
    (hq : q∈splitSupport r) (hq' : q'∈splitSupport r) (ne : q≠q')
    (tag : (r.factorization q).factorization 2=(r.factorization q').factorization 2) :
    ∃ (P Q : ℕ→Prop) (μ ν : ℝ), 0<μ ∧ 0<ν ∧
      Tendsto (primeShare P) atTop (𝓝 μ) ∧ Tendsto (primeShare Q) atTop (𝓝 ν) ∧
      (∀ p, P p → ¬Q p) ∧ ∀ p p', P p → Q p' → ∃ x y : ℕ,
        Row t r N p x ∧ Row t r N p' y ∧ x.factorization q≠y.factorization q ∧
        ∀ i≤N, observed r N p x i=observed r N p' y i := by
  have rp : 0<r := by omega
  have sub : splitSupport r⊆(4*r^N).primeFactors := by
    rw [Nat.primeFactors_mul (by decide : 4≠0) (pow_ne_zero _ rp.ne'),Nat.primeFactors_pow _ en.ne']
    exact fun j hj => mem_union_right _ (mem_filter.mp hj).1
  have pos (j : ℕ) (hj : j∈splitSupport r) : 0<r.factorization j := by
    obtain ⟨pr,dvd,nz⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hj).1
    exact (pr.dvd_iff_one_le_factorization nz).mp dvd
  obtain ⟨b,c,μ,ν,mpos,npos,D,E,disj,coll⟩ :=
    PrimePositionLabelRecovery.positive_density_collision (t:=t) (a:=(r.factorization ·))
      (show (4*r^N)%3≠0 by rw [class_four rc]; decide) sub hq hq' ne (pos _ hq) (pos _ hq') tag
  let family (v : ℕ→ℕ) (p : ℕ) := cylinder t (4*r^N) (splitSupport r) v p ∧ towerLaw t 4 r N p
  have lift {v : ℕ→ℕ} {val : ℝ}
      (dist : Tendsto (primeShare (cylinder t (4*r^N) (splitSupport r) v)) atTop (𝓝 val)) :
      Tendsto (primeShare (family v)) atTop (𝓝 val) := by
    apply PrimePositionResidueDensity.transfer dist (tower_density_zero t 4 r N (by decide) rp)
    intro p hp clean
    exact ⟨And.left,fun h => ⟨h,by by_contra f; exact clean ⟨hp,f⟩⟩⟩
  refine ⟨family b,family c,μ,ν,mpos,npos,lift D,lift E,
    fun p hb hc => disj p hb.1 hc.1,?_⟩
  rintro p p' ⟨cb,law⟩ ⟨cc,law'⟩
  obtain ⟨x,y,ex,ey,diff,obs⟩ := coll p p' cb cc
  have R : Row t r N p x := ⟨rc,cb.1,ex,law⟩
  have S : Row t r N p' y := ⟨rc,cc.1,ey,law'⟩
  refine ⟨x,y,R,S,diff,fun i hi => ?_⟩
  rw [observed_eq_readout R hi,observed_eq_readout S hi,readout_as_sample,readout_as_sample]
  exact obs i

private theorem prime_above {P : ℕ→Prop} {μ : ℝ} (pos : 0<μ)
    (density : Tendsto (primeShare P) atTop (𝓝 μ)) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B<p ∧ P p := by
  by_contra! missing
  have zero : Tendsto (primeShare P) atTop (𝓝 0) := by
    apply PrimePositionResidueDensity.transfer (PrimeMultiplierLaw.prefix_zero 0) (PrimeMultiplierLaw.prefix_zero B)
    intro p hp large
    exact ⟨fun h => (missing p hp (by omega) h).elim,fun h => by omega⟩
  exact pos.ne' (tendsto_nhds_unique density zero)

/-- Above any prime cutoff, the measured initial normalized discrepancies
identify all labelled split-prime valuations on all observed prime rows
if and only if the dyadic valuations of the multiplier exponents are distinct. -/
theorem prime_rows_identifiable_iff {t r N : ℕ} (rc : r%3=1) (en : 0<N)
    (len : (splitSupport r).card≤N) (B : ℕ) :
    (∀ p p' x y : ℕ, p.Prime → p'.Prime → B<p → B<p' →
      Row t r N p x → Row t r N p' y →
      (∀ j<(splitSupport r).card, observed r N p x (j+1)=observed r N p' y (j+1)) →
      ∀ q∈splitSupport r,x.factorization q=y.factorization q) ↔
      Set.InjOn (fun q => (r.factorization q).factorization 2) (splitSupport r:Set ℕ) := by
  refine ⟨?_,fun tags _ _ _ _ _ _ _ _ R S => (observations_iff_labels R S len len tags).mp⟩
  intro recover q hq q' hq' tag
  by_contra ne
  obtain ⟨P,Q,μ,ν,pm,pn,D,E,_,coll⟩ := positive_density_observed_collision
    (t:=t) rc en hq hq' ne tag
  obtain ⟨p,hp,big,hP⟩ := prime_above pm D B
  obtain ⟨p',hp',big',hQ⟩ := prime_above pn E B
  obtain ⟨x,y,R,S,diff,obs⟩ := coll p p' hP hQ
  exact diff (recover p p' x y hp hp' big big' R S (fun j hj => obs _ (by omega)) q hq)

#print axioms gap_three_row
#print axioms row_exception_density
#print axioms observed_eq_readout
#print axioms roots_of_observations
#print axioms observations_iff_spectrum
#print axioms observations_iff_labels
#print axioms two_observations_uniform
#print axioms positive_density_observed_collision
#print axioms prime_rows_identifiable_iff

end ErdosStraus.PrimePositionObservedSpectrum
