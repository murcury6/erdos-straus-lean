import ErdosStraus.PrimePositionRowSpectrum

namespace ErdosStraus.PrimePositionLabelRecovery

open Finset

/-- The absolute value of the root of an Euler factor with multiplier
exponent a and initial exponent b. -/
def rootSize (a b : ℕ) : ℚ := (2*(b:ℚ)+1)/(2*(a:ℚ))

/-- The roots observed without their prime labels, with multiplicities. -/
def spectrum (S : Finset ℕ) (a b : ℕ→ℕ) : Multiset ℚ :=
  S.val.map (fun q => rootSize (a q) (b q))

private theorem cross {a a' b b' : ℕ} (ha : 0<a) (ha' : 0<a') :
    rootSize a b=rootSize a' b' ↔ a'*(2*b+1)=a*(2*b'+1) := by
  unfold rootSize
  rw [div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    exact_mod_cast (show (a':ℚ)*(2*b+1)=a*(2*b'+1) by linarith only [h])
  · intro h
    have h' : (a':ℚ)*(2*b+1)=a*(2*b'+1) := by exact_mod_cast h
    linarith only [h']

/-- A rational root remembers the dyadic valuation of the
multiplier exponent, regardless of the initial exponent. -/
theorem equal_root_tag {a a' b b' : ℕ} (ha : 0<a) (ha' : 0<a')
    (eq : rootSize a b=rootSize a' b') : a.factorization 2=a'.factorization 2 := by
  have h := congrArg (fun n : ℕ => n.factorization 2) ((cross ha ha').mp eq)
  have odd (v : ℕ) : (2*v+1).factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  simp only [Nat.factorization_mul ha'.ne' (by omega : 2*b+1≠0),
    Nat.factorization_mul ha.ne' (by omega : 2*b'+1≠0),Finsupp.add_apply,odd,add_zero] at h
  exact h.symm

/-- Distinct dyadic valuations label all the roots. Thus the unordered
spectrum uniquely identifies the initial exponent at each labeled prime. -/
theorem recover_labels {S : Finset ℕ} {a b c : ℕ→ℕ} (pos : ∀ q∈S,0<a q)
    (tags : Set.InjOn (fun q => (a q).factorization 2) (S:Set ℕ))
    (obs : spectrum S a b=spectrum S a c) : ∀ q∈S,b q=c q := by
  intro q hq
  have mem : rootSize (a q) (b q)∈spectrum S a b := Multiset.mem_map.mpr ⟨q,hq,rfl⟩
  rw [obs] at mem
  obtain ⟨q',hq',eq⟩ := Multiset.mem_map.mp mem
  have id := tags hq' hq (equal_root_tag (pos _ hq') (pos _ hq) eq)
  subst q'
  have h := Nat.eq_of_mul_eq_mul_left (pos q hq) ((cross (pos q hq) (pos q hq)).mp eq)
  omega

private theorem odd_exponent (a : ℕ) (pos : 0<a) :
    ∃ v, a=2^a.factorization 2*(2*v+1) := by
  have o := Nat.not_dvd_ordCompl Nat.prime_two pos.ne'
  let u := ordCompl[2] a
  have odd : u%2=1 := by change ¬2∣u at o; omega
  refine ⟨u/2,?_⟩
  rw [show 2*(u/2)+1=u by omega]
  exact (Nat.ordProj_mul_ordCompl_eq_self a 2).symm

/-- If two multiplier exponents have the same dyadic valuation, explicit
different initial exponents give the same multiset of roots. The remaining
labels are identical in the two profiles. -/
theorem label_collision {S : Finset ℕ} {a : ℕ→ℕ} {q r : ℕ} (hq : q∈S) (hr : r∈S)
    (ne : q≠r) (aq : 0<a q) (ar : 0<a r)
    (tag : (a q).factorization 2=(a r).factorization 2) :
    ∃ b c : ℕ→ℕ, b q≠c q ∧ b r≠c r ∧
      (∀ i, i≠q → i≠r → b i=c i) ∧ spectrum S a b=spectrum S a c := by
  obtain ⟨u,U⟩ := odd_exponent _ aq
  obtain ⟨v,V⟩ := odd_exponent _ ar
  rw [←tag] at V
  let d : ℕ := 2^(a q).factorization 2
  change a q=d*(2*u+1) at U
  change a r=d*(2*v+1) at V
  let b := fun i : ℕ => if i=q then u else if i=r then 3*v+1 else 0
  let c := fun i : ℕ => if i=q then 3*u+1 else if i=r then v else 0
  have lo : rootSize (a q) (b q)=rootSize (a r) (c r) := by
    apply (cross aq ar).mpr
    simp [b,c,ne.symm]
    rw [U,V]
    ring
  have hi : rootSize (a r) (b r)=rootSize (a q) (c q) := by
    apply (cross ar aq).mpr
    simp [b,c,ne.symm]
    rw [U,V]
    ring
  refine ⟨b,c,by simp [b,c]; omega,by simp [b,c,ne.symm]; omega,
    fun i g h => by simp [b,c,g,h],?_⟩
  let T := (S.erase q).erase r
  have nr : r∉T := Finset.notMem_erase r (S.erase q)
  have nq : q∉T := fun h => notMem_erase q S (mem_of_mem_erase h)
  have rep : S=insert q (insert r T) := by
    dsimp [T]
    rw [insert_erase (mem_erase.mpr ⟨ne.symm,hr⟩),insert_erase hq]
  have rest : spectrum T a b=spectrum T a c := by
    apply Multiset.map_congr rfl
    intro i hi
    have gh : i≠q := fun e => nq (e ▸ hi)
    have g : i≠r := fun e => nr (e ▸ hi)
    simp [b,c,gh,g]
  have ins (s : Finset ℕ) (i : ℕ) (g : ℕ→ℕ) (ni : i∉s) :
      spectrum (insert i s) a g=rootSize (a i) (g i) ::ₘ spectrum s a g := by
    unfold spectrum
    simp [Finset.insert_val_of_notMem ni]
  have nq' : q∉insert r T := by simp [ne,nq]
  rw [rep,ins _ _ _ nq',ins _ _ _ nq',ins _ _ _ nr,ins _ _ _ nr,rest,lo,hi]
  exact Multiset.cons_swap ..

/-- Exact identifiability criterion for arbitrary multiplier and a single
unordered row spectrum. -/
theorem universally_identifiable_iff {S : Finset ℕ} {a : ℕ→ℕ}
    (pos : ∀ q∈S,0<a q) :
    (∀ b c : ℕ→ℕ, spectrum S a b=spectrum S a c → ∀ q∈S,b q=c q) ↔
      Set.InjOn (fun q => (a q).factorization 2) (S:Set ℕ) := by
  refine ⟨?_,fun tags b c h => recover_labels pos tags h⟩
  intro unique q hq r hr eq
  by_contra ne
  obtain ⟨b,c,bad,_,_,obs⟩ := label_collision hq hr ne (pos q hq) (pos r hr) eq
  exact bad (unique b c obs q hq)

/-- Roots and normalized slopes are interchangeable, including multiplicity. -/
theorem reciprocal_spectrum (S : Finset ℕ) (a b : ℕ→ℕ) :
    (spectrum S a b).map (fun z : ℚ => z⁻¹) =
      S.val.map (fun q => (2*(a q:ℚ))/(2*(b q:ℚ)+1)) := by
  simp [spectrum,rootSize,Multiset.map_map]

/-- A normalized row observation at position i. -/
def sample (S : Finset ℕ) (a b : ℕ→ℕ) (i : ℚ) : ℚ :=
  ∏ q∈S, (1+i*((2*(a q:ℚ))/(2*(b q:ℚ)+1)))

/-- The two profiles in a root collision have identical normalized observations
at every position, including positions beyond the degree of the polynomial. -/
theorem equal_samples {S : Finset ℕ} {a b c : ℕ→ℕ}
    (obs : spectrum S a b=spectrum S a c) (i : ℚ) : sample S a b i=sample S a c i := by
  have h := congrArg (fun s : Multiset ℚ => s.map (fun z => z⁻¹)) obs
  dsimp only at h
  simp only [reciprocal_spectrum] at h
  have e := congrArg (fun s : Multiset ℚ => (s.map (fun z => 1+i*z)).prod) h
  simpa only [Multiset.map_map,Function.comp_def,Finset.prod_map_val,sample] using e

theorem all_positions_collision {S : Finset ℕ} {a : ℕ→ℕ} {q r : ℕ} (hq : q∈S)
    (hr : r∈S) (ne : q≠r) (aq : 0<a q) (ar : 0<a r)
    (tag : (a q).factorization 2=(a r).factorization 2) :
    ∃ b c : ℕ→ℕ, b q≠c q ∧ b r≠c r ∧ (∀ j, j≠q → j≠r → b j=c j) ∧
      ∀ i : ℚ, sample S a b i=sample S a c i := by
  obtain ⟨b,c,neq,ner,out,h⟩ := label_collision hq hr ne aq ar tag
  exact ⟨b,c,neq,ner,out,equal_samples h⟩

open Filter PrimePositionBiasCylinder PrimeDensityDiagonal PrimePositionThreePowerTower
open scoped Topology

private theorem positive_profile_density {n : ℕ} (nc : n%3≠0) (t : ℕ)
    {S : Finset ℕ} (sub : S⊆n.primeFactors) (v : ℕ→ℕ) :
    ∃ μ : ℝ, 0<μ ∧ Tendsto (primeShare (cylinder t n S v)) atTop (𝓝 μ) := by
  refine ⟨_,?_,cylinder_density t n nc S sub v⟩
  have hn : 0<(n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<n)
  apply mul_pos (by positivity)
  apply Finset.prod_pos
  intro q hq
  have hq' : 1<(q:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (sub hq)).one_lt
  unfold geometric
  apply div_pos (sub_pos.mpr ((div_lt_iff₀ (by linarith)).mpr (by linarith))) (by positivity)

private theorem sample_congr {S : Finset ℕ} {a b c : ℕ→ℕ} (eq : ∀ q∈S,b q=c q)
    (i : ℚ) : sample S a b i=sample S a c i := by
  exact prod_congr rfl (fun q hq => by rw [eq q hq])

/-- Every colliding pair of labels yields two disjoint, positive-prime-density
families of actual first denominators with the same normalized observations. -/
theorem positive_density_collision {n t : ℕ} {S : Finset ℕ} {a : ℕ→ℕ}
    (nc : n%3≠0) (sub : S⊆n.primeFactors) {q r : ℕ} (hq : q∈S) (hr : r∈S)
    (ne : q≠r) (aq : 0<a q) (ar : 0<a r)
    (tag : (a q).factorization 2=(a r).factorization 2) :
    ∃ (b c : ℕ→ℕ) (μ ν : ℝ), 0<μ ∧ 0<ν ∧
      Tendsto (primeShare (cylinder t n S b)) atTop (𝓝 μ) ∧
      Tendsto (primeShare (cylinder t n S c)) atTop (𝓝 ν) ∧
      (∀ p, cylinder t n S b p → ¬cylinder t n S c p) ∧
      ∀ p p', cylinder t n S b p → cylinder t n S c p' →
        ∃ x y : ℕ, n*x=p+gap t ∧ n*y=p'+gap t ∧ x.factorization q≠y.factorization q ∧
          ∀ i : ℚ, sample S a (x.factorization ·) i=sample S a (y.factorization ·) i := by
  obtain ⟨b,c,bad,_,_,rows⟩ := all_positions_collision hq hr ne aq ar tag
  obtain ⟨μ,pm,hm⟩ := positive_profile_density nc t sub b
  obtain ⟨ν,pn,hn⟩ := positive_profile_density nc t sub c
  refine ⟨b,c,μ,ν,pm,pn,hm,hn,?_,?_⟩
  · rintro p ⟨_,x,hx,bx⟩ ⟨_,y,hy,cy⟩
    have eq : x=y := Nat.eq_of_mul_eq_mul_left (by omega : 0<n) (hx.trans hy.symm)
    subst y
    exact bad ((bx q hq).symm.trans (cy q hq))
  · rintro p p' ⟨_,x,hx,bx⟩ ⟨_,y,hy,cy⟩
    exact ⟨x,y,hx,hy,by rwa [bx q hq,cy q hq],fun i =>
      (sample_congr bx i).trans ((rows i).trans (sample_congr cy i).symm)⟩

private theorem actual_spectrum (r x : ℕ) :
    (PrimePositionRowSpectrum.spectrum r x).map (fun z : ℚ => z⁻¹) =
      spectrum (splitSupport r) (r.factorization ·) (x.factorization ·) := by
  simp [PrimePositionRowSpectrum.spectrum,PrimePositionRowSpectrum.localSlope,
    spectrum,rootSize,Multiset.map_map]

/-- For a multiplier with distinct dyadic tags the first d nontrivial
readouts determine the labelled valuations of the initial denominator. -/
theorem readouts_recover_labels (r x y : ℕ)
    (tags : Set.InjOn (fun q => (r.factorization q).factorization 2) (splitSupport r:Set ℕ))
    (obs : ∀ j < (splitSupport r).card,
      PrimePositionRowSpectrum.readout r x (j+1)=PrimePositionRowSpectrum.readout r y (j+1)) :
    ∀ q∈splitSupport r, x.factorization q=y.factorization q := by
  have slopes := (PrimePositionRowSpectrum.readouts_iff_spectrum r x r y rfl).mp obs
  apply recover_labels (a := (r.factorization ·)) ?_ tags
  · rw [←actual_spectrum,←actual_spectrum,slopes]
  · intro q mem
    obtain ⟨qp,dvd,nz⟩ := Nat.mem_primeFactors.mp (mem_filter.mp mem).1
    exact (qp.dvd_iff_one_le_factorization nz).mp dvd

private theorem realize {S : Finset ℕ} (prime : ∀ q∈S,q.Prime) (v : ℕ→ℕ) :
    ∃ x : ℕ, ∀ q∈S,x.factorization q=v q := by
  classical
  let f : ℕ →₀ ℕ := Finsupp.onFinset S (fun q => if q∈S then v q else 0)
    (by intro q h; by_contra no; simp [no] at h)
  have hp : ∀ q∈f.support,q.Prime := fun q h => prime q (Finsupp.support_onFinset_subset h)
  use f.prod (· ^ ·)
  intro q hq
  rw [Nat.prod_pow_factorization_eq_self hp]
  simp [f,hq]

private theorem spectrum_congr {S : Finset ℕ} {a b c : ℕ→ℕ} (eq : ∀ q∈S,b q=c q) :
    spectrum S a b=spectrum S a c := by
  exact Multiset.map_congr rfl (fun q mem => by rw [eq q mem])

/-- Exact inverse criterion for the normalized samples of genuine integer
denominators at any fixed multiplier, including repeated prime powers. -/
theorem readouts_identifiable_iff (r : ℕ) :
    (∀ x y : ℕ, (∀ j < (splitSupport r).card,
      PrimePositionRowSpectrum.readout r x (j+1)=PrimePositionRowSpectrum.readout r y (j+1)) →
      ∀ q∈splitSupport r,x.factorization q=y.factorization q) ↔
    Set.InjOn (fun q => (r.factorization q).factorization 2) (splitSupport r:Set ℕ) := by
  refine ⟨?_,fun tags x y => readouts_recover_labels r x y tags⟩
  intro inv
  have pos (q : ℕ) (h : q∈splitSupport r) : 0<r.factorization q := by
    obtain ⟨qp,dvd,nz⟩ := Nat.mem_primeFactors.mp (mem_filter.mp h).1
    exact (qp.dvd_iff_one_le_factorization nz).mp dvd
  have pr (q : ℕ) (h : q∈splitSupport r) : q.Prime :=
    Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  apply (universally_identifiable_iff pos).mp
  intro b c equal q hq
  obtain ⟨x,bx⟩ := realize pr b
  obtain ⟨y,cy⟩ := realize pr c
  have roots := (spectrum_congr (a := (r.factorization ·)) bx).trans
    (equal.trans (spectrum_congr cy).symm)
  rw [←actual_spectrum,←actual_spectrum] at roots
  have slopes := congrArg (fun s : Multiset ℚ => s.map (fun z => z⁻¹)) roots
  simp only [Multiset.map_map,Function.comp_def,inv_inv,Multiset.map_id'] at slopes
  have obs := (PrimePositionRowSpectrum.readouts_iff_spectrum r x r y rfl).mpr slopes
  exact (bx q hq).symm.trans ((inv x y obs q hq).trans (cy q hq))

/-- Conditional mass for a labelled pair, with tail ratios u and v. -/
def pairMass (u v : ℝ) (a b : ℕ) : ℝ := (1-u)*(1-v)*u^a*v^b

/-- Swapping two exponents favors assigning the larger exponent to the
smaller prime, which has the larger geometric tail ratio. -/
theorem sorted_pair_optimal {u v : ℝ} (hv : 0≤v) (huv : v≤u) (hu : u≤1)
    {a b : ℕ} (hab : b≤a) : pairMass u v b a≤pairMass u v a b := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hab
  have hp : v^j≤u^j := pow_le_pow_left₀ hv huv j
  have hc : 0≤(1-u)*(1-v)*u^b*v^b := by
    have : 0≤u := hv.trans huv
    have : 0≤1-v := by linarith
    have : 0≤1-u := by linarith
    positivity
  simpa only [pairMass,pow_add,mul_assoc,mul_comm,mul_left_comm] using
    mul_le_mul_of_nonneg_left hp hc

/-- Summing the masses of all optimally labelled two-prime profiles. The
nonnegative difference between the two exponents is the inner index. -/
theorem sorted_pair_mass_sum {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (hu' : u<1) (hv' : v<1) :
    (∑' b : ℕ, ∑' j : ℕ, pairMass u v (b+j) b)=(1-v)/(1-u*v) := by
  have huv : u*v<1 := (mul_le_of_le_one_right hu hv'.le).trans_lt hu'
  have form (b j : ℕ) : pairMass u v (b+j) b=((1-u)*(1-v)*(u*v)^b)*u^j := by
    simp only [pairMass,pow_add,mul_pow]
    ring
  calc
    _ = ∑' b : ℕ, ((1-u)*(1-v)*(1-u)⁻¹)*(u*v)^b := by
      apply tsum_congr
      intro b
      simp_rw [form]
      rw [tsum_mul_left,tsum_geometric_of_lt_one hu hu']
      ring
    _ = _ := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one (mul_nonneg hu hv) huv]
      field_simp [(sub_pos.mpr hu').ne',(sub_pos.mpr huv).ne']

/-- Sharp two-prime mass at the squarefree multiplier 7*13. -/
theorem seven_thirteen_sorted_mass :
    (∑' b : ℕ, ∑' j : ℕ, pairMass (1/7) (1/13) (b+j) b)=14/15 := by
  rw [sorted_pair_mass_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

#print axioms equal_root_tag
#print axioms recover_labels
#print axioms label_collision
#print axioms universally_identifiable_iff
#print axioms all_positions_collision
#print axioms positive_density_collision
#print axioms readouts_recover_labels
#print axioms readouts_identifiable_iff
#print axioms sorted_pair_optimal
#print axioms sorted_pair_mass_sum
#print axioms seven_thirteen_sorted_mass

end ErdosStraus.PrimePositionLabelRecovery
