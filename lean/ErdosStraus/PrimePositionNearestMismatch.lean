import ErdosStraus.PrimePositionRowStability
import ErdosStraus.PrimePositionInverseDensity
import ErdosStraus.PrimePositionElevenBridge

namespace ErdosStraus.PrimePositionNearestMismatch

open Finset Filter PrimeDensityDiagonal PrimePositionRowStability PrimePositionRowSpectrum
open PrimePositionObservedSpectrum PrimePositionBiasCylinder PrimePositionInverseDensity
open PrimePositionResidueDensity PrimePositionThreePowerTower PrimePositionBiasProgression
open scoped Classical Topology

/-- Local contribution to one plus the defect, at denominator-to-multiplier exponent ratio z. -/
def price (z : ℚ) : ℚ := (3125/729:ℚ)*(z+2)^6/(z*(z+4)^5)

/-- The first possible positive increase for an odd multiplier exponent E. -/
def firstCost (E : ℕ) : ℚ := price (1+2/(E:ℚ))-1

private theorem price_one : price 1 = 1 := by norm_num [price]

set_option maxHeartbeats 2000000 in
private theorem increasing {a b : ℚ} (ha : 1≤a) (hab : a<b) : price a<price b := by
  let u := a-1
  let h := b-a
  have hu : 0≤u := by dsimp [u]; linarith
  have hh : 0<h := by dsimp [h]; linarith
  have aa : a=1+u := by dsimp [u]; ring
  have bb : b=1+u+h := by dsimp [u,h]; ring
  rw [price,price,aa,bb,div_lt_div_iff₀ (by positivity) (by positivity)]
  apply sub_pos.mp
  ring_nf
  positivity

private theorem increasing_le {a b : ℚ} (ha : 1≤a) (hab : a≤b) : price a≤price b := by
  rcases hab.lt_or_eq with h|rfl
  · exact (increasing ha h).le
  · exact le_rfl

private theorem homogeneous (e d : ℚ) (he : 0<e) (hd : 0<d) :
    price (d/e) = (3125/729:ℚ)*(d+2*e)^6/(d*(d+4*e)^5) := by
  unfold price
  field_simp [he.ne',hd.ne',show d+4*e≠0 by positivity]

set_option maxHeartbeats 1000000 in
private theorem reflection (u h : ℚ) (hu : 0<u) (hh : 0<h) :
    price ((u+2*h)/(u+h)) < price (u/(u+h)) := by
  rw [homogeneous _ _ (by positivity) (by positivity),homogeneous _ _ (by positivity) hu,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  apply sub_pos.mp
  ring_nf
  positivity

/-- If a paritied exponent d misses e by at least k, the cheapest choice is e+k.
The same displacement on the smaller side always costs strictly more. -/
theorem nearest_local {e d k : ℕ} (he : 0<e) (hd : 0<d) (hk : 0<k)
    (miss : e+k≤d ∨ d+k≤e) :
    price (1+(k:ℚ)/e) ≤ price ((d:ℚ)/e) ∧
    (price (1+(k:ℚ)/e)=price ((d:ℚ)/e) ↔ d=e+k) := by
  have ee : (0:ℚ)<e := by exact_mod_cast he
  have dd : (0:ℚ)<d := by exact_mod_cast hd
  have kk : (0:ℚ)<k := by exact_mod_cast hk
  have one : (1:ℚ)≤1+k/e := by have := div_pos kk ee; linarith
  have norm : 1+(k:ℚ)/e=((e:ℚ)+k)/e := by field_simp
  rcases miss with ge|le
  · have ge' : (e:ℚ)+k≤d := by exact_mod_cast ge
    have rel : 1+(k:ℚ)/e≤d/e := by rw [norm]; exact div_le_div_of_nonneg_right ge' ee.le
    refine ⟨increasing_le one rel,?_,⟩
    constructor
    · intro eq
      by_contra bad
      have lt : (e:ℚ)+k<d := by exact_mod_cast (show e+k<d by omega)
      have lt' : 1+(k:ℚ)/e<d/e := by rw [norm]; exact div_lt_div_of_pos_right lt ee
      exact (increasing one lt').ne eq
    · rintro rfl
      simp [norm]
  · have le' : (d:ℚ)+k≤e := by exact_mod_cast le
    let h : ℚ := e-d
    have hh : 0<h := by dsimp [h]; linarith
    have rel : 1+(k:ℚ)/e≤((d:ℚ)+2*h)/e := by
      rw [norm]
      apply div_le_div_of_nonneg_right _ ee.le
      dsimp [h]
      linarith
    have cmp := reflection (d:ℚ) h dd hh
    rw [show (d:ℚ)+h=e by dsimp [h]; ring] at cmp
    have strict := (increasing_le one rel).trans_lt cmp
    exact ⟨strict.le,⟨fun e => (strict.ne e).elim,fun eq => by omega⟩⟩

private theorem odd_miss {e v : ℕ} (odd : e%2=1) (diff : 2*v+1≠e) :
    e+2≤2*v+1 ∨ 2*v+1+2≤e := by omega

private theorem cost_pos {e : ℕ} (he : 0<e) : 0<firstCost e := by
  have ep : (0:ℚ)<e := by exact_mod_cast he
  have l : (1:ℚ)<1+2/e := by
    have : (0:ℚ)<2/e := by positivity
    linarith
  have h := increasing le_rfl l
  rw [price_one] at h
  exact sub_pos.mpr h

private theorem price_calibrated {e d : ℕ} (odd : e%2=1) (form : Odd d) :
    1≤price ((d:ℚ)/e) ∧ (price ((d:ℚ)/e)=1 ↔ d=e) := by
  have he : 0<e := by omega
  by_cases eq : d=e
  · subst d
    simp [div_self (by exact_mod_cast he.ne' : (e:ℚ)≠0),price_one]
  obtain ⟨v,rfl⟩ := form
  have h := (nearest_local he (by omega) (by decide : 0<2) (odd_miss odd eq)).1
  have c := cost_pos he
  unfold firstCost at c
  have l : 1<price (((2*v+1:ℕ):ℚ)/e) := by linarith
  exact ⟨l.le,⟨fun h => (l.ne' h).elim,fun h => (eq h).elim⟩⟩

private theorem cross_lower {e E v : ℕ} (odd : e%2=1) (cap : e≤E) (diff : 2*v+1≠e) :
    price (1+2/(E:ℚ)) ≤ price (((2*v+1:ℕ):ℚ)/e) ∧
    (price (1+2/(E:ℚ))=price (((2*v+1:ℕ):ℚ)/e) ↔ e=E ∧ 2*v+1=e+2) := by
  have he : 0<e := by omega
  have ep : (0:ℚ)<e := by exact_mod_cast he
  have Ep : (0:ℚ)<E := by exact_mod_cast he.trans_le cap
  have cap' : (e:ℚ)≤E := by exact_mod_cast cap
  have rel : (1:ℚ)+2/E≤1+2/e := by
    gcongr
  have one : (1:ℚ)≤1+2/E := by
    have : (0:ℚ)<2/E := by positivity
    linarith
  have l := increasing_le one rel
  have loc := nearest_local he (by omega) (by decide : 0<2) (odd_miss odd diff)
  refine ⟨l.trans loc.1,?_⟩
  constructor
  · intro eq
    have eqe : e=E := by
      by_contra bad
      have lt : (e:ℚ)<E := by exact_mod_cast (show e<E by omega)
      have small : (1:ℚ)+2/E<1+2/e := by gcongr
      exact ((increasing one small).trans_le loc.1).ne eq
    exact ⟨eqe,loc.2.mp (le_antisymm loc.1 (by rw [←eq]; exact l))⟩
  · rintro ⟨rfl,e'⟩
    exact loc.2.mpr e'

private def score (r x q : ℕ) : ℚ :=
  price (((2*x.factorization q+1:ℕ):ℚ)/r.factorization q)

private theorem measured_product {t r N p x : ℕ} (R : Row t r N p x) (en : 2≤N) :
    defect (splitSupport r).card (observed r N p x 1) (observed r N p x 2)+1 =
      ∏ q∈splitSupport r,score r x q := by
  rw [observed_eq_readout R (by omega : 1≤N),observed_eq_readout R en,readout_prod,readout_prod]
  rw [defect,sub_add_cancel,←prod_const,←prod_pow,←prod_mul_distrib,←prod_pow,←prod_div_distrib]
  apply prod_congr rfl
  intro q hq
  have ep := Nat.mem_primeFactors.mp (mem_filter.mp hq).1
  have he : 0<r.factorization q := (ep.1.dvd_iff_one_le_factorization ep.2.2).mp ep.2.1
  have he' : (0:ℚ)<r.factorization q := by exact_mod_cast he
  unfold score
  rw [homogeneous _ _ he' (by positivity)]
  unfold localSlope
  push_cast
  field_simp
  ring

/-- The extremizing profile increases precisely one endpoint valuation by one
at a prime whose multiplier exponent is the upper bound E. -/
def raised (r x E : ℕ) : Prop := ∃ q∈splitSupport r, r.factorization q=E ∧
  ∀ j∈splitSupport r, 2*x.factorization j+1=r.factorization j+(if j=q then 2 else 0)

/-- For odd split exponents, this is the exact smallest nonzero measured
defect. Equality characterizes every extremizing endpoint. -/
theorem nearest_row {t r N p x E : ℕ} (R : Row t r N p x) (en : 2≤N)
    (odd : oddExponents r) (cap : ∀ q∈splitSupport r,r.factorization q≤E)
    (miss : ∃ q∈splitSupport r,2*x.factorization q+1≠r.factorization q) :
    let D := defect (splitSupport r).card (observed r N p x 1) (observed r N p x 2)
    firstCost E≤D ∧ (D=firstCost E ↔ raised r x E) := by
  classical
  dsimp only
  obtain ⟨q,hq,bad⟩ := miss
  let S := splitSupport r
  let f := score r x
  have cal (j : ℕ) (hj : j∈S) : 1≤f j ∧ (f j=1 ↔ 2*x.factorization j+1=r.factorization j) :=
    price_calibrated (odd j hj) ⟨x.factorization j,rfl⟩
  have loc := cross_lower (odd q hq) (cap q hq) bad
  change price (1+2/(E:ℚ))≤f q ∧ _ at loc
  have rest : 1≤∏ j∈S.erase q,f j := by
    simpa using prod_le_prod (s:=S.erase q) (f:=fun _ => (1:ℚ)) (g:=f)
      (fun _ _ => zero_le_one) (fun j hj => (cal j (mem_of_mem_erase hj)).1)
  have whole := measured_product R en
  change _=∏ j∈S,f j at whole
  have peel := Finset.mul_prod_erase S f hq
  have low : f q≤∏ j∈S,f j := by
    rw [←peel]
    exact le_mul_of_one_le_right (zero_le_one.trans (cal q hq).1) rest
  refine ⟨by unfold firstCost; linarith only [whole,loc.1,low],?_⟩
  constructor
  · intro eq
    have eqw : (∏ j∈S,f j)=price (1+2/(E:ℚ)) := by unfold firstCost at eq; linarith only [eq,whole]
    have eqf := le_antisymm loc.1 (low.trans eqw.le)
    obtain ⟨big,step⟩ := loc.2.mp eqf
    have eqr : (∏ j∈S.erase q,f j)=1 := by
      apply mul_left_cancel₀ (show f q≠0 by have := (cal q hq).1; linarith)
      rw [peel,eqw,eqf,mul_one]
    refine ⟨q,hq,big,fun j hj => ?_⟩
    by_cases e : j=q
    · simpa [e] using step
    · have other : f j=1 := by
        by_contra bad'
        have strict := prod_lt_prod (s:=S.erase q) (f:=fun _ => (1:ℚ)) (g:=f)
          (fun _ _ => one_pos) (fun k hk => (cal k (mem_of_mem_erase hk)).1)
          ⟨j,mem_erase.mpr ⟨e,hj⟩,lt_of_le_of_ne (cal j hj).1 (Ne.symm bad')⟩
        simp [eqr] at strict
      simpa [e] using (cal j hj).2.mp other
  · rintro ⟨s,hs,big,pattern⟩
    have step : 2*x.factorization s+1=r.factorization s+2 := by simpa using pattern s hs
    have eqs := (cross_lower (odd s hs) (cap s hs) (by omega : 2*x.factorization s+1≠r.factorization s)).2.mpr ⟨big,step⟩
    have all : (∏ j∈S.erase s,f j)=1 := by
      apply prod_eq_one
      intro j hj
      obtain ⟨diff,mem⟩ := mem_erase.mp hj
      exact (cal j mem).2.mpr (by simpa [diff] using pattern j mem)
    rw [←Finset.mul_prod_erase S f hs,all,mul_one] at whole
    change price (1+2/(E:ℚ))=f s at eqs
    unfold firstCost
    linarith only [whole,eqs]

#print axioms nearest_local
#print axioms nearest_row

private def bumped (r q j : ℕ) := r.factorization j/2 + if j=q then 1 else 0

/-- The event uses only the actual observations and the known maximum
multiplier exponent. -/
def nearestEvent (t r N E p : ℕ) : Prop := p%3=2 ∧ ∃ x : ℕ, (4*r^N)*x=p+gap t ∧
  defect (splitSupport r).card (observed r N p x 1) (observed r N p x 2)=firstCost E

private theorem event_union {t r N E p : ℕ} (rc : r%3=1) (en : 2≤N) (ep : 0<E)
    (odd : oddExponents r) (cap : ∀ q∈splitSupport r,r.factorization q≤E)
    (law : towerLaw t 4 r N p) :
    nearestEvent t r N E p ↔ ∃ q∈(splitSupport r).filter (fun q => r.factorization q=E),
      cylinder t (4*r^N) (splitSupport r) (bumped r q) p := by
  constructor
  · rintro ⟨pc,x,e,val⟩
    have R : Row t r N p x := ⟨rc,pc,e,law⟩
    have miss : ∃ q∈splitSupport r,2*x.factorization q+1≠r.factorization q := by
      by_contra! aligned
      have w := measured_product R en
      have one : (∏ q∈splitSupport r,score r x q)=1 := by
        apply prod_eq_one
        intro q hq
        exact (price_calibrated (odd q hq) ⟨x.factorization q,rfl⟩).2.mpr (aligned q hq)
      linarith only [w,one,val,cost_pos ep]
    obtain ⟨q,hq,big,align⟩ := (nearest_row R en odd cap miss).2.mp val
    refine ⟨q,mem_filter.mpr ⟨hq,big⟩,pc,x,e,fun j hj => ?_⟩
    have h := align j hj
    have od := odd j hj
    unfold bumped
    split_ifs at * <;> omega
  · rintro ⟨q,hq,pc,x,e,align⟩
    obtain ⟨hq,big⟩ := mem_filter.mp hq
    have R : Row t r N p x := ⟨rc,pc,e,law⟩
    have pat (j : ℕ) (hj : j∈splitSupport r) :
        2*x.factorization j+1=r.factorization j+(if j=q then 2 else 0) := by
      have h := align j hj
      have od := odd j hj
      unfold bumped at h
      split_ifs at * <;> omega
    have step : 2*x.factorization q+1=r.factorization q+2 := by simpa using pat q hq
    have bad : 2*x.factorization q+1≠r.factorization q := by rw [step]; omega
    exact ⟨pc,x,e,(nearest_row R en odd cap ⟨q,hq,bad⟩).2.mpr ⟨q,hq,big,pat⟩⟩

private theorem union_density (S : Finset ℕ) (P : ℕ→ℕ→Prop) (d : ℕ→ℝ)
    (dist : ∀ q∈S,Tendsto (primeShare (P q)) atTop (𝓝 (d q)))
    (apart : ∀ q∈S,∀ j∈S,∀ p,P q p → P j p → q=j) :
    Tendsto (primeShare (fun p => ∃ q∈S,P q p)) atTop (𝓝 (∑ q∈S,d q)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have eq : primeShare (fun _ : ℕ => False)=(fun _ => 0) := by funext X; simp [primeShare]
    simp [eq]
  | @insert j S fresh ih =>
    have smaller := ih (fun q hq => dist q (mem_insert_of_mem hq))
      (fun q hq k hk => apart q (mem_insert_of_mem hq) k (mem_insert_of_mem hk))
    have h := PrimePositionElevenBridge.add_disjoint (dist j (mem_insert_self ..)) smaller
      (fun p jp ⟨q,hq,qp⟩ => fresh ((apart j (mem_insert_self ..) q (mem_insert_of_mem hq) p jp qp).symm ▸ hq))
    simpa [sum_insert fresh] using h

/-- Exact unconditional prime density for the closest incorrect observed
row, summed over all primes attaining the maximum multiplier exponent. -/
theorem nearest_density {r N E : ℕ} (rc : r%3=1) (en : 2≤N) (ep : 0<E)
    (split : ∀ q∈r.primeFactors,q%3=1) (odd : oddExponents r)
    (cap : ∀ q∈splitSupport r,r.factorization q≤E) (t : ℕ) :
    Tendsto (primeShare (nearestEvent t r N E)) atTop
      (𝓝 ((1/(4*(r:ℝ)^N*∏ q∈splitSupport r,(q:ℝ)^(r.factorization q/2)))*
        ∑ q∈(splitSupport r).filter (fun q => r.factorization q=E),1/(q:ℝ))) := by
  let S := splitSupport r
  let T := S.filter (fun q => r.factorization q=E)
  let P := fun q => cylinder t (4*r^N) S (bumped r q)
  let A : ℝ := 1/(4*(r:ℝ)^N*∏ q∈S,(q:ℝ)^(r.factorization q/2))
  have rp : 0<r := by omega
  have sub : S⊆(4*r^N).primeFactors := by
    rw [Nat.primeFactors_mul (by decide : 4≠0) (pow_ne_zero _ rp.ne'),
      Nat.primeFactors_pow _ (by omega : N≠0)]
    exact fun q h => mem_union_right _ (mem_filter.mp h).1
  have dist (q : ℕ) (hq : q∈T) : Tendsto (primeShare (P q)) atTop (𝓝 (A*(1/(q:ℝ)))) := by
    have hq' := (mem_filter.mp hq).1
    have h := cylinder_density t (4*r^N) (by rw [PrimePositionRowSamples.class_four rc]; decide)
      S sub (bumped r q)
    dsimp only [S] at h
    rw [cylinder_mass rc (by omega) split] at h
    have fix (j : ℕ) : (j:ℝ)^(if j=q then 1 else 0 : ℕ) = if j=q then (q:ℝ) else 1 := by
      by_cases hit : j=q <;> simp [hit]
    have val : (∏ j∈S,(j:ℝ)^(bumped r q j))=(∏ j∈S,(j:ℝ)^(r.factorization j/2))*q := by
      simp only [bumped,pow_add,prod_mul_distrib,fix]
      simp [hq']
    change Tendsto (primeShare (P q)) atTop (𝓝 (1/(4*(r:ℝ)^N*∏ j∈S,(j:ℝ)^(bumped r q j)))) at h
    simpa [A,val,mul_assoc,one_div,mul_inv_rev,mul_comm,mul_left_comm] using h
  have apart (q : ℕ) (hq : q∈T) (j : ℕ) (_ : j∈T) (p : ℕ) (v : P q p) (w : P j p) : q=j := by
    obtain ⟨_,x,edge,h⟩ := v
    obtain ⟨_,y,edge',h'⟩ := w
    have eq := Nat.eq_of_mul_eq_mul_left (by positivity : 0<4*r^N) (edge.trans edge'.symm)
    subst y
    by_contra bad
    have first := h q (mem_filter.mp hq).1
    have second := h' q (mem_filter.mp hq).1
    simp [bumped,bad] at first second
    omega
  have summed := union_density T P (fun q => A*(1/(q:ℝ))) dist apart
  rw [←Finset.mul_sum] at summed
  apply transfer summed (tower_density_zero t 4 r N (by decide) rp)
  intro p hp good
  exact event_union rc en ep odd cap (by by_contra bad; exact good ⟨hp,bad⟩)

#print axioms nearest_density

private theorem minimum_local (e v : ℕ) (he : 0<e) :
    price ((((2*(e/2)+1:ℕ):ℚ))/e) ≤ price ((((2*v+1:ℕ):ℚ))/e) ∧
    (price ((((2*(e/2)+1:ℕ):ℚ))/e)=price ((((2*v+1:ℕ):ℚ))/e) ↔ v=e/2) := by
  have ep : (0:ℚ)<e := by exact_mod_cast he
  by_cases od : e%2=1
  · rw [show 2*(e/2)+1=e by omega,div_self ep.ne',price_one]
    have c := price_calibrated od (show Odd (2*v+1) from ⟨v,rfl⟩)
    exact ⟨c.1,⟨fun h => by have := c.2.mp h.symm; omega,
      fun h => (c.2.mpr (by omega)).symm⟩⟩
  · have miss : e+1≤2*v+1 ∨ (2*v+1)+1≤e := by omega
    have loc := nearest_local he (by omega) (by decide : 0<1) miss
    have ed : (((2*(e/2)+1:ℕ):ℚ))/e=1+1/(e:ℚ) := by
      rw [show 2*(e/2)+1=e+1 by omega]
      push_cast
      field_simp
    rw [ed]
    exact ⟨loc.1,⟨fun h => by have := loc.2.mp h; omega,
      fun h => loc.2.mpr (by omega)⟩⟩

/-- The least possible observed defect for this multiplier, including
when even exponents make defect zero impossible. -/
def floorCost (r : ℕ) : ℚ :=
  (∏ q∈splitSupport r,price ((((2*(r.factorization q/2)+1:ℕ):ℚ))/r.factorization q))-1

/-- For arbitrary split exponents the absolute minimum is attained by the
unique profile v_q(x)=floor(v_q(r)/2). -/
theorem global_minimum {t r N p x : ℕ} (R : Row t r N p x) (en : 2≤N) :
    let D := defect (splitSupport r).card (observed r N p x 1) (observed r N p x 2)
    floorCost r≤D ∧ (D=floorCost r ↔ ∀ q∈splitSupport r,x.factorization q=r.factorization q/2) := by
  dsimp only
  let S := splitSupport r
  let m := fun q => price ((((2*(r.factorization q/2)+1:ℕ):ℚ))/r.factorization q)
  let f := score r x
  have ep (q : ℕ) (hq : q∈S) : 0<r.factorization q := by
    obtain ⟨pr,d,nz⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hq).1
    exact (pr.dvd_iff_one_le_factorization nz).mp d
  have pos (q : ℕ) (hq : q∈S) : 0<m q := by
    have := ep q hq
    dsimp [m,price]
    positivity
  have lc (q : ℕ) (hq : q∈S) : m q≤f q ∧ (m q=f q ↔ x.factorization q=r.factorization q/2) :=
    minimum_local _ _ (ep q hq)
  have le := prod_le_prod (fun q h => (pos q h).le) (fun q h => (lc q h).1)
  have w := measured_product R en
  change _=∏ q∈S,f q at w
  change (∏ q∈S,m q)-1≤_ ∧ (_=(∏ q∈S,m q)-1 ↔ _)
  refine ⟨by linarith only [le,w],?_⟩
  constructor
  · intro eq q hq
    apply (lc q hq).2.mp
    by_contra bad
    have strict := prod_lt_prod pos (fun q h => (lc q h).1) ⟨q,hq,lt_of_le_of_ne (lc q hq).1 bad⟩
    linarith only [eq,w,strict]
  · intro al
    have eq := prod_congr (s₁:=S) (s₂:=S) rfl (fun q h => (lc q h).2.mpr (al q h))
    linarith only [eq,w]

def floorEvent (t r N p : ℕ) : Prop := p%3=2 ∧ ∃ x : ℕ, (4*r^N)*x=p+gap t ∧
  defect (splitSupport r).card (observed r N p x 1) (observed r N p x 2)=floorCost r

/-- The mass of the minimum is always positive, even when its value is
strictly positive. -/
theorem floor_density {r N : ℕ} (rc : r%3=1) (en : 2≤N)
    (split : ∀ q∈r.primeFactors,q%3=1) (t : ℕ) :
    Tendsto (primeShare (floorEvent t r N)) atTop
      (𝓝 (1/(4*(r:ℝ)^N*∏ q∈splitSupport r,(q:ℝ)^(r.factorization q/2)))) := by
  have rp : 0<r := by omega
  have sub : splitSupport r⊆(4*r^N).primeFactors := by
    rw [Nat.primeFactors_mul (by decide : 4≠0) (pow_ne_zero _ rp.ne'),
      Nat.primeFactors_pow _ (by omega : N≠0)]
    exact fun q h => mem_union_right _ (mem_filter.mp h).1
  have d := cylinder_density t (4*r^N) (by rw [PrimePositionRowSamples.class_four rc]; decide)
    _ sub (fun q => r.factorization q/2)
  rw [cylinder_mass rc (by omega) split] at d
  apply transfer d (tower_density_zero t 4 r N (by decide) rp)
  intro p hp good
  have law : towerLaw t 4 r N p := by by_contra bad; exact good ⟨hp,bad⟩
  constructor
  · rintro ⟨pc,x,e,val⟩
    exact ⟨pc,x,e,(global_minimum (show Row t r N p x from ⟨rc,pc,e,law⟩) en).2.mp val⟩
  · rintro ⟨pc,x,e,al⟩
    exact ⟨pc,x,e,(global_minimum (show Row t r N p x from ⟨rc,pc,e,law⟩) en).2.mpr al⟩

#print axioms global_minimum
#print axioms floor_density

private theorem cost_formula {E : ℕ} (he : 0<E) :
    firstCost E = (3125/729:ℚ)*(3*(E:ℚ)+2)^6/((E+2)*(5*E+2)^5)-1 := by
  have ep : (0:ℚ)<E := by exact_mod_cast he
  rw [firstCost,show 1+2/(E:ℚ)=((E:ℚ)+2)/E by field_simp,
    homogeneous _ _ ep (by positivity)]
  ring

/-- Two explicit envelopes give the correct inverse-square scale at every
positive multiplier exponent and the exact leading constant at infinity. -/
theorem radius_bounds {E : ℕ} (he : 0<E) :
    16/(15*((E:ℚ)+2)^2)<firstCost E ∧ firstCost E<16/(15*(E:ℚ)^2) := by
  have ep : (0:ℚ)<E := by exact_mod_cast he
  rw [cost_formula he]
  constructor <;> apply sub_pos.mp <;> field_simp <;> ring_nf <;> positivity

private noncomputable def scaledCost (u : ℝ) : ℝ :=
  (2430000+4752000*u+3542400*u^2+1193472*u^3+153344*u^4)/
    (729*(1+2*u)*(5+2*u)^5)

theorem radius_limit :
    Tendsto (fun E : ℕ => (E:ℝ)^2*(firstCost E:ℝ)) atTop (𝓝 (16/15:ℝ)) := by
  have cont : ContinuousAt scaledCost 0 := by
    unfold scaledCost
    fun_prop (disch := norm_num)
  have inv : Tendsto (fun E : ℕ => (E:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  rw [show (16/15:ℝ)=scaledCost 0 by norm_num [scaledCost]]
  apply (cont.tendsto.comp inv).congr'
  filter_upwards [eventually_gt_atTop 0] with E he
  change scaledCost ((E:ℝ)⁻¹)=(E:ℝ)^2*(firstCost E:ℝ)
  have ep : (0:ℝ)<E := by exact_mod_cast he
  rw [cost_formula he]
  unfold scaledCost
  push_cast
  field_simp
  ring

#print axioms radius_bounds
#print axioms radius_limit

end ErdosStraus.PrimePositionNearestMismatch
