import ErdosStraus.PrimePositionSixteenPercent

namespace ErdosStraus.PrimePositionElevenMirror

open Filter Finset PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionCRTProduct
open PrimePositionFiniteMarks PrimePositionElevenBridge
open scoped Classical Topology

private theorem mass (P : ℕ → Prop) (X : ℕ) :
    primeShare P X = ((sample P X).card : ℝ) / (((range X).filter Nat.Prime).card:ℝ) := by
  have h : {p : ℕ | p<X ∧ p.Prime ∧ P p} = ↑(sample P X) := by ext p; simp [sample]
  simp [primeShare,h]

theorem rows {t m : ℕ} {P : ℕ → Prop} {d : ℝ} (H : Fiber t P d)
    (hm : 0<m) (ht : m.Coprime t) (R : Finset ℕ) (hr : ∀ a∈R, a<m ∧ a.Coprime m) :
    Tendsto (primeShare (fun p => P p ∧ p%m∈R)) atTop (𝓝 ((R.card:ℝ)*(d/m.totient))) := by
  have row (a : ℕ) (ha : a∈R) :
      Tendsto (primeShare (fun p => P p ∧ p%m=a)) atTop (𝓝 (d/m.totient)) := by
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (hr a ha).1] using H m a hm ht (hr a ha).2
  have lim := tendsto_finset_sum R row
  simp only [sum_const,nsmul_eq_mul] at lim
  apply lim.congr
  intro X
  simp only [mass,←Finset.sum_div]
  apply congrArg (fun n : ℝ => n / (((range X).filter Nat.Prime).card:ℝ))
  have filterEq (S : ℕ → Prop) [DecidablePred S] :
      sample (fun p => P p ∧ S p) X = (sample P X).filter S := by
    ext p
    simp [sample,and_assoc]
  have eqn : ∑ a∈R,(sample (fun p => P p ∧ p%m=a) X).card =
      (sample (fun p => P p ∧ p%m∈R) X).card := by
    simp_rw [filterEq]
    exact sum_card_fiberwise_eq_card_filter _ R (fun p => p%m)
  exact_mod_cast eqn

def base (negative : Bool) : ℕ := if negative then 21 else 1
def extra (negative : Bool) : Finset ℕ := if negative then {13,17,29,41} else {5,9,25,37}
def witness (negative : Bool) (p : ℕ) : Prop :=
  11<p ∧ (p%44=base negative ∨ (¬avoids primes p ∧ p%44∈extra negative))

noncomputable def witnessMass : ℝ := 1/20 + (1-(weight primes : ℝ))/5

/-- Both signs have exactly the same density. In the negative case the
residues modulo eleven are the negatives of those in the positive case. -/
theorem witness_density (negative : Bool) :
    Tendsto (primeShare (witness negative)) atTop (𝓝 witnessMass) := by
  have baseData : ∀ b : Bool, base b<44 ∧ (base b).Coprime 44 ∧ base b ∉ extra b := by decide +kernel
  have extraData : ∀ b : Bool, (extra b).card=4 ∧ ∀ a∈extra b, a<44 ∧ a.Coprime 44 := by decide +kernel
  have raw := unrestricted 44 (base negative) (by decide) (by decide) (baseData negative).2.1
  have hb : Tendsto (primeShare (fun p => p%44=base negative)) atTop (𝓝 (1/20)) := by
    simpa only [true_and,Nat.ModEq,Nat.mod_eq_of_lt (baseData negative).1,
      show Nat.totient 44=20 by decide,Nat.cast_ofNat] using raw
  have full : Fiber (modulusSupport primes) (fun _ => True) 1 :=
    support unrestricted (fun Q _ => Nat.coprime_one_right Q)
  have cm := diff full (fiber_of_admissible primes primes_admissible) (fun _ _ => trivial)
  have K := fiber_congr (R:=fun p => ¬avoids primes p) cm (fun _ => ⟨And.right,fun h => ⟨trivial,h⟩⟩)
  have marked := rows K (by decide : 0<44) primes_coprime (extra negative) (extraData negative).2
  rw [(extraData negative).1,show Nat.totient 44=20 by decide] at marked
  have both := add_disjoint hb marked (fun p he hm => (baseData negative).2.2 (he ▸ hm.2))
  have small : Tendsto (primeShare (fun p => p≤11)) atTop (𝓝 0) := by
    have zero : primeShare (fun _ => False) = (fun _ => (0:ℝ)) := by funext X; simp [primeShare]
    apply zero_of_eventually_imp (F:=fun _ => False) _ (by rw [zero]; exact tendsto_const_nhds)
    filter_upwards [eventually_gt_atTop (11:ℕ)] with p hp h
    omega
  have cleaned := transfer (P:=witness negative) both small (fun p _ h => by
    simp only [witness,show 11<p by omega,true_and])
  convert cleaned using 2
  unfold witnessMass
  push_cast
  ring

theorem witness_positive {p : ℕ} (hp : p.Prime) (h : witness false p) :
    p%4=1 ∧ PrimePositionDoubleLaw.doubles 3 p := by
  apply certified_implies_doubles (P:=avoids primes) _ hp
  · obtain ⟨hl,hits⟩ := h
    refine ⟨hl,?_⟩
    simpa [base,extra,and_comm] using hits
  · intro n hn hl h4 hr hm
    obtain ⟨q,hq,e,he,hd,hu⟩ := has_mark hm
    obtain ⟨hqP,h4q,hqr⟩ := primes_eligible q hq
    exact PrimePositionElevenValuation.doubles_of_valuation hn hl h4 hr hqP h4q hqr
      (allowed_levels he).1 (allowed_levels he).2 hd hu

#print axioms rows
#print axioms witness_density
#print axioms witness_positive

end ErdosStraus.PrimePositionElevenMirror
