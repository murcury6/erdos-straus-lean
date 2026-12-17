import ErdosStraus.PrimePositionQuinticSymmetry
import ErdosStraus.PrimePositionResidueDensity

namespace ErdosStraus.PrimePositionElevenLower

open Finset Filter PrimePositionCounts PrimePositionResidueDensity PrimeDensityDiagonal
open scoped Topology

/-- Exact doubling at the third candidate, restricted to the gap-eleven progression. -/
def elevenBalanced (p : ℕ) : Prop :=
  p%4=1 ∧ typeICount 4 p (p/4+3) = 2*typeIICount 4 p (p/4+3)

private def squareInput (p : ℕ) : Prop := p%11=3 ∨ p%11=4 ∨ p%11=5 ∨ p%11=9

/-- A prime dividing x to exponent exactly two supplies a period of five. -/
theorem of_mark {p q : ℕ} (hp : p.Prime) (hl : 11<p) (hp4 : p%4=1)
    (hr : p%11=3 ∨ p%11=4 ∨ p%11=5 ∨ p%11=9) (hq : q.Prime)
    (hqr : (q:ZMod 11)=3 ∨ (q:ZMod 11)=4 ∨ (q:ZMod 11)=5 ∨ (q:ZMod 11)=9)
    (hd : q^2 ∣ p/4+3) (hn : ¬q^3 ∣ p/4+3) : elevenBalanced p := by
  let x := p/4+3
  have hx : x≠0 := by dsimp [x]; omega
  have hv : x.factorization q=2 := by
    have low := (hq.pow_dvd_iff_le_factorization hx).mp hd
    have high : ¬3 ≤ x.factorization q := fun h => hn ((hq.pow_dvd_iff_le_factorization hx).mpr h)
    omega
  have primeMem : q ∈ x.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,hv]
    decide
  refine ⟨hp4,PrimePositionQuinticSymmetry.gap_eleven_type_ratio hp (by decide : 2≤4) hl
    (show 4*x=p+11 by dsimp [x]; omega) primeMem (by rw [hv]) hqr ?_⟩
  rw [← ZMod.natCast_mod p 11]
  rcases hr with h|h|h|h <;> rw [h] <;> decide

private def base (p : ℕ) : Prop := p%44=1
private def squareRows : Finset ℕ := {5,9,25,37}
private def threeMarks : Finset ℕ := {7,25}
private def fiveMarks : Finset ℕ := {14,39,64,89}
private def otherAtThree : Finset ℕ :=
  (range 27).filter fun r => r.Coprime 27 ∧ r ∉ threeMarks

-- Each coefficient is one modulo its coordinate and zero modulo the others.
private def rowsThree : Finset ℕ := (squareRows ×ˢ threeMarks).image
  fun t => (837*t.1+352*t.2)%1188
private def rowsFive : Finset ℕ := ((squareRows ×ˢ otherAtThree) ×ˢ fiveMarks).image
  fun t => (91125*t.1.1+55000*t.1.2+2376*t.2)%148500

set_option maxRecDepth 8192 in
private theorem dataThree :
    rowsThree.card=8 ∧ ∀ a∈rowsThree, a<1188 ∧ a.Coprime 1188 ∧
      a%4=1 ∧ (a%11=3 ∨ a%11=4 ∨ a%11=5 ∨ a%11=9) ∧ (a%27=7 ∨ a%27=25) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem dataFive :
    rowsFive.card=256 ∧ ∀ a∈rowsFive, a<148500 ∧ a.Coprime 148500 ∧
      a%4=1 ∧ (a%11=3 ∨ a%11=4 ∨ a%11=5 ∨ a%11=9) ∧
      a%27≠7 ∧ a%27≠25 ∧ (a%125=14 ∨ a%125=39 ∨ a%125=64 ∨ a%125=89) := by
  decide +kernel

attribute [irreducible] rowsThree rowsFive

private def three (p : ℕ) : Prop := p%1188∈rowsThree
private def five (p : ℕ) : Prop := p%148500∈rowsFive

private theorem three_properties {p : ℕ} (h : three p) :
    p%4=1 ∧ squareInput p ∧ (p%27=7 ∨ p%27=25) := by
  obtain ⟨_,_,h4,hs,hm⟩ := dataThree.2 (p%1188) h
  simp only [Nat.mod_mod_of_dvd p (by decide : 4∣1188),Nat.mod_mod_of_dvd p (by decide : 11∣1188),Nat.mod_mod_of_dvd p (by decide : 27∣1188)] at h4 hs hm
  unfold squareInput
  exact ⟨h4,hs,hm⟩

private theorem five_properties {p : ℕ} (h : five p) :
    p%4=1 ∧ squareInput p ∧ p%27≠7 ∧ p%27≠25 ∧
      (p%125=14 ∨ p%125=39 ∨ p%125=64 ∨ p%125=89) := by
  obtain ⟨_,_,h4,hs,h7,h25,hm⟩ := dataFive.2 (p%148500) h
  simp only [Nat.mod_mod_of_dvd p (by decide : 4∣148500),Nat.mod_mod_of_dvd p (by decide : 11∣148500),Nat.mod_mod_of_dvd p (by decide : 27∣148500),Nat.mod_mod_of_dvd p (by decide : 125∣148500)] at h4 hs h7 h25 hm
  unfold squareInput
  exact ⟨h4,hs,h7,h25,hm⟩

/-- Reduced progression classes certified by the two small primes 3 and 5. -/
def witnessed (p : ℕ) : Prop := base p ∨ three p ∨ five p

theorem witnessed_implies_balance {p : ℕ} (hp : p.Prime) (h : witnessed p) : elevenBalanced p := by
  rcases h with baseCase | threeCase | fiveCase
  · unfold base at baseCase
    have hl : 11<p := by have := hp.two_le; omega
    have h1 : p%11=1 := by omega
    have hpr : (p:ZMod 11)=1 := by rw [←ZMod.natCast_mod p 11,h1]; rfl
    have result := exact_type_ratio_of_prime_residue_one hp (by decide : 2≤4) (by decide : 0<11)
      hl (show 4*(p/4+3)=p+11 by omega) hpr
    exact ⟨by omega,by simpa using result⟩
  · obtain ⟨h4,hs,hm⟩ := three_properties threeCase
    apply of_mark (q:=3) hp (by omega) h4 hs (by decide) (by decide) <;> norm_num <;> omega
  · obtain ⟨h4,hs,_,_,hm⟩ := five_properties fiveCase
    apply of_mark (q:=5) hp (by omega) h4 hs (by decide) (by decide) <;> norm_num <;> omega

private theorem sample_or (P Q : ℕ → Prop) (hd : ∀ n, P n → ¬Q n) (X : ℕ) :
    (sample (fun n => P n ∨ Q n) X).card = (sample P X).card + (sample Q X).card := by
  classical
  have eqn : sample (fun n => P n ∨ Q n) X = sample P X ∪ sample Q X := by
    ext n
    simp only [sample,mem_filter,mem_range,mem_union]
    tauto
  rw [eqn,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro n hn hm
  exact hd n (mem_filter.mp hn).2.2 (mem_filter.mp hm).2.2

private theorem base_disjoint (p : ℕ) (hb : base p) : ¬(three p ∨ five p) := by
  intro h
  have hs : squareInput p := h.elim (fun t => (three_properties t).2.1) (fun t => (five_properties t).2.1)
  unfold squareInput at hs
  unfold base at hb
  omega

private theorem marks_disjoint (p : ℕ) (h : three p) : ¬five p := by
  intro t
  have hm := (three_properties h).2.2
  obtain ⟨_,_,h7,h25,_⟩ := five_properties t
  omega

private theorem singleton_density (m : ℕ) (hm : 1<m) :
    Tendsto (primeShare fun p => p%m=1) atTop (𝓝 (1/(m.totient:ℝ))) := by
  simpa using classes (by omega : 0<m) {1} (fun a ha => by simp only [mem_singleton] at ha; subst a; exact ⟨hm,Nat.coprime_one_left _⟩)

/-- Lower-bound witness density among the primes congruent to one modulo four. -/
theorem witnessed_density :
    Tendsto (relative witnessed (fun p => p%4=1)) atTop (𝓝 (119/750)) := by
  have denom : Tendsto (primeShare fun p => p%4=1) atTop (𝓝 (1/2)) := by
    simpa [show Nat.totient 4=2 by decide] using singleton_density 4 (by decide)
  have partA : Tendsto (primeShare base) atTop (𝓝 (1/20)) := by
    simpa [base,show Nat.totient 44=20 by decide] using singleton_density 44 (by decide)
  have t27 : Nat.totient 27=18 := by decide
  have t125 : Nat.totient 125=100 := by decide
  have t1188 : Nat.totient 1188=360 := by
    rw [show 1188=44*27 by decide,Nat.totient_mul (by decide),t27,show Nat.totient 44=20 by decide]
  have t148500 : Nat.totient 148500=36000 := by
    rw [show 148500=1188*125 by decide,Nat.totient_mul (by decide),t1188,t125]
  have partB := classes (show 0<1188 by decide) rowsThree (fun a ha => ⟨(dataThree.2 a ha).1,(dataThree.2 a ha).2.1⟩)
  have partC := classes (show 0<148500 by decide) rowsFive (fun a ha => ⟨(dataFive.2 a ha).1,(dataFive.2 a ha).2.1⟩)
  have a := relative_limit (Q:=fun p => p%4=1) (by norm_num) partA denom
  have b := relative_limit (Q:=fun p => p%4=1) (by norm_num) partB denom
  have c := relative_limit (Q:=fun p => p%4=1) (by norm_num) partC denom
  have eqn (X : ℕ) : relative witnessed (fun p => p%4=1) X =
      relative base (fun p => p%4=1) X +
      (relative three (fun p => p%4=1) X + relative five (fun p => p%4=1) X) := by
    unfold relative
    rw [show witnessed = (fun n => base n ∨ three n ∨ five n) from rfl,
      sample_or base _ base_disjoint,sample_or three five marks_disjoint]
    simp only [Nat.cast_add,add_div]
  have total := a.add (b.add c)
  rw [dataThree.1,dataFive.1,t1188,t148500] at total
  norm_num at total
  exact total.congr (fun X => (eqn X).symm)

/-- Every real number below 119/750 is eventually a strict lower bound for
the observed relative fraction of actual third-position doublings. -/
theorem third_conditional_lower {t : ℝ} (ht : t<119/750) :
    ∀ᶠ X in atTop, t < relative elevenBalanced (fun p => p%4=1) X := by
  classical
  filter_upwards [witnessed_density.eventually (eventually_gt_nhds ht)] with X hw
  apply hw.trans_le
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨bound,prime,good⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨bound,prime,witnessed_implies_balance prime good⟩

/-- The ordinary relative lower density at gap eleven is at least 119/750. -/
theorem third_liminf_lower :
    119/750 ≤ liminf (relative elevenBalanced (fun p => p%4=1)) atTop := by
  classical
  have upper (X : ℕ) : relative elevenBalanced (fun p => p%4=1) X ≤ 1 := by
    apply div_le_one_of_le₀ _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    simp only [sample,mem_filter] at hp ⊢
    exact ⟨hp.1,hp.2.1,hp.2.2.1⟩
  apply (le_liminf_iff (isCoboundedUnder_ge_of_le atTop upper) ?_).mpr
  · exact fun _ ht => third_conditional_lower ht
  · refine ⟨0,show ∀ᶠ X : ℕ in atTop, 0 ≤ relative elevenBalanced (fun p => p%4=1) X from ?_⟩
    exact Eventually.of_forall fun X => by unfold relative; positivity

#print axioms third_liminf_lower
#print axioms of_mark
#print axioms witnessed_implies_balance
#print axioms witnessed_density
#print axioms third_conditional_lower

end ErdosStraus.PrimePositionElevenLower
