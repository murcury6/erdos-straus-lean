import ErdosStraus.PrimePositionCubicClassification
import ErdosStraus.PrimePositionPositiveHalf

namespace ErdosStraus.PrimePositionSevenGCD

open Finset Filter PrimePositionCounts PrimePositionSevenInequality
open PrimePositionCubicProgressions PrimePositionCubicClassification
open scoped Classical Topology

private theorem odd_product (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ n, Odd (f n)) :
    Odd (∏ n∈s, f n) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha]; exact (hf a).mul ih

private theorem gcd_from_ratio {a b s v : ℕ} (hlt : a<2*b)
    (hs : Odd s) (hv : Odd v) (hbias : 3*(2*(b:ℤ)-(a:ℤ))=(s:ℤ))
    (hr : (a:ℚ)/(2*(b:ℚ))=((v:ℚ)-1)/((v:ℚ)+1)) :
    a.gcd b=2*b-a := by
  let g := 2*b-a
  have hg : 2*b=a+g := by dsimp [g]; omega
  have hb : 0<b := by omega
  obtain ⟨u,hu⟩ := hv
  have hcross := (div_eq_div_iff (by positivity : 2*(b:ℚ)≠0)
    (by positivity : (v:ℚ)+1≠0)).mp hr
  rw [hu] at hcross
  push_cast at hcross
  have hac : a*(u+1)=(2*b)*u := by
    exact_mod_cast (show (a:ℚ)*((u:ℚ)+1)=(2*(b:ℚ))*u by linear_combination hcross / 2)
  have ha : a=g*u := by nlinarith only [hac,congrArg (·*u) hg]
  have dA : g∣a := ⟨u,ha⟩
  have dB : g∣2*b := hg ▸ dvd_add dA dvd_rfl
  have ho : Odd g := by
    obtain ⟨w,hw⟩ := hs
    rw [Nat.odd_iff]
    omega
  exact Nat.dvd_antisymm (Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right a b) 2)
    (Nat.gcd_dvd_left a b)) (Nat.dvd_gcd dA (ho.coprime_two_right.dvd_of_dvd_mul_left dB))

/-- On the nonsquare branch, the exact signed count imbalance is also
the greatest common divisor of the two true completion counts. -/
theorem gap_seven_gcd {p x q : ℕ} (hp : p.Prime) (hl : 7<p)
    (he : 4*x=p+7) (hq : q∈x.primeFactors) (hv : x.factorization q=1)
    (hqr : (q:ZMod 7)=2 ∨ (q:ZMod 7)=4)
    (hpr : (p:ZMod 7)=3 ∨ (p:ZMod 7)=5 ∨ (p:ZMod 7)=6) :
    (typeICount 4 p x).gcd (typeIICount 4 p x)=2*typeIICount 4 p x-typeICount 4 p x := by
  apply gcd_from_ratio (s:=sevenBias x) (v:=nonsquareDivisorCount x)
    (gap_seven_typeI_lt_twice_typeII hp hl he hq hv hqr hpr)
  · unfold sevenBias
    apply odd_product
    intro n
    split
    · exact ⟨x.factorization n,rfl⟩
    · exact odd_one
  · unfold nonsquareDivisorCount
    apply odd_product
    intro n
    split
    · exact odd_one
    · exact ⟨x.factorization n,rfl⟩
  · exact gap_seven_exact_bias hp hl he hq hv hqr hpr
  · exact gap_seven_nonsquare_ratio hp hl he hq hv hqr hpr

/-- Equality of the gcd and the positive imbalance in the observable counts. -/
def positiveGcdIdentity (p : ℕ) : Prop :=
  let a:=typeICount 4 p (p/4+2)
  let b:=typeIICount 4 p (p/4+2)
  a<2*b ∧ a.gcd b=2*b-a

theorem gcd_identity_iff_nonresidue {p : ℕ} (hp : p.Prime) (hl : 7<p)
    (hp4 : p%4=1) (hm : HasCubicMark p) : positiveGcdIdentity p ↔ ¬squareSeven p := by
  obtain ⟨hbal,hless⟩ := classified_of_mark hp hl hp4 hm
  constructor
  · intro hi hsq
    exact hi.1.ne (hbal.mpr hsq)
  · intro hs
    obtain ⟨q,hq,hv,hr⟩ := sevenWitness_of_mark hp4 hm
    have hz : p%7≠0 := by
      intro hz
      have hd := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)
      omega
    have lift {a : ℕ} (h : p%7=a) : (p:ZMod 7)=(a:ℕ) := by rw [←ZMod.natCast_mod p 7,h]
    have hn : p%7=3 ∨ p%7=5 ∨ p%7=6 := by unfold squareSeven at hs; omega
    have hpr : (p:ZMod 7)=3 ∨ (p:ZMod 7)=5 ∨ (p:ZMod 7)=6 := by
      rcases hn with h|h|h
      · exact Or.inl (lift h)
      · exact Or.inr (Or.inl (lift h))
      · exact Or.inr (Or.inr (lift h))
    exact ⟨(hless hs).1,gap_seven_gcd hp hl (by omega) hq hv (Or.inl hr) hpr⟩

def gcdException (p : ℕ) : Prop := 7<p ∧ p%4=1 ∧ ¬(positiveGcdIdentity p ↔ ¬squareSeven p)

/-- A power saving for exceptions to the gcd classification on all three
nonsquares and all three squares. -/
theorem few_gcd_exceptions (δ : ℝ) (hd : 0<δ) (hδ : δ<1/192) :
    ∀ᶠ X : ℕ in atTop, (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ gcdException p} : ℝ)
      ≤ 7*X*(Real.log X)^(-(1+δ)) := by
  apply few_exceptions_of_mark _ δ hd hδ
  rintro p hp ⟨hl,h4,hbad⟩ hm
  exact hbad (gcd_identity_iff_nonresidue hp hl h4 hm)

noncomputable section

private def sel (P : ℕ → Prop) (X : ℕ) := (range X).filter fun p => p.Prime ∧ P p
private def base (p : ℕ) : Prop := p%4=1
private def missed (p : ℕ) : Prop := p.Prime ∧ base p ∧ ¬balancedSeven p ∧ ¬positiveGcdIdentity p

/-- Proportion within p=1 mod 4 where the gcd is the positive count imbalance. -/
def positiveGcdShare (X : ℕ) : ℝ :=
  ((sel (fun p => base p ∧ positiveGcdIdentity p) X).card:ℝ) / (sel base X).card

private theorem missed_relative :
    Tendsto (fun X : ℕ => ((sel missed X).card:ℝ)/(sel base X).card) atTop (𝓝 0) := by
  have hmiss : Tendsto (PrimeDensityDiagonal.primeShare missed) atTop (𝓝 0) := by
    apply PrimeDensityDiagonal.zero_of_eventually_imp (F:=fun p => ¬HasCubicMark p) _ 
      (primeShare_zero_of_mark (fun _ _ h => h))
    filter_upwards [eventually_ge_atTop (8:ℕ)] with p hl hm mark
    obtain ⟨hp,h4,nb,ng⟩ := hm
    have sq := (gcd_identity_iff_nonresidue hp (by omega) h4 mark).not.mp ng
    exact nb ((classified_of_mark hp (by omega) h4 mark).1.mpr (Classical.not_not.mp sq))
  let w (X : ℕ) := Real.log X / X
  have allp : Tendsto (fun X : ℕ => (((range X).filter Nat.Prime).card:ℝ)*w X)
      atTop (𝓝 1) := by
    simpa [w,←mul_div_assoc,Subsingleton.elim (α:=ZMod 1) _ (1:ZMod 1)] using
      PrimePositionAPCount.count_in_class (1:ZMod 1) isUnit_one
  have he (p : ℕ) : (p:ZMod 4)=1 ↔ base p := by
    change (p:ZMod 4)=((1:ℕ):ZMod 4) ↔ p%4=1
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (by decide : 1<4)]
  have classp : Tendsto (fun X : ℕ => ((sel base X).card:ℝ)*w X) atTop (𝓝 (1/2)) := by
    have h := PrimePositionAPCount.count_in_class (1:ZMod 4) isUnit_one
    rw [show Nat.totient 4=2 by decide,Nat.cast_ofNat,←one_div] at h
    apply h.congr'
    exact Eventually.of_forall fun X => by simp [w,sel,he,mul_div_assoc]
  have hr := hmiss.mul (allp.div classp (by norm_num))
  rw [zero_mul] at hr
  apply hr.congr'
  filter_upwards [eventually_ge_atTop (6:ℕ)] with X hx
  have wpos : w X≠0 := (div_pos
    (Real.log_pos (by exact_mod_cast (show 1<X by omega))) (by positivity)).ne'
  have hpos : ((((range X).filter Nat.Prime).card:ℝ))≠0 := by
    exact_mod_cast (card_pos.mpr ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩).ne'
  have hs : {p : ℕ | p<X ∧ p.Prime ∧ missed p}=↑(sel missed X) := by ext; simp [sel]
  change PrimeDensityDiagonal.primeShare missed X *
    (((((range X).filter Nat.Prime).card:ℝ)*w X)/(((sel base X).card:ℝ)*w X))=_
  simp only [PrimeDensityDiagonal.primeShare,hs,Set.ncard_coe_finset,mul_div_mul_right _ _ wpos]
  exact div_mul_div_cancel₀ hpos

/-- Exactly half of the primes p congruent to one modulo four satisfy the
positive gcd identity at their second candidate denominator. -/
theorem positive_gcd_share_tendsto_half : Tendsto positiveGcdShare atTop (𝓝 (1/2)) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub
    PrimePositionHalfDensity.balancedShare_tendsto_half |>.sub missed_relative
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (6:ℕ)] with X hx
  let S := sel base X
  let A := sel (fun p => base p ∧ balancedSeven p) X
  let G := sel (fun p => base p ∧ positiveGcdIdentity p) X
  let F := sel missed X
  have card : S.card=A.card+G.card+F.card := by
    simp only [S,A,G,F,sel,card_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro p _
    have disj (ht : positiveGcdIdentity p) : ¬balancedSeven p := ht.1.ne
    by_cases hp : p.Prime <;> by_cases h4 : base p <;> by_cases hb : balancedSeven p <;>
      by_cases hg : positiveGcdIdentity p <;> simp_all [missed]
  have hmem : 5∈S := by
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by decide,show 5%4=1 by decide⟩
  have hpos : (S.card:ℝ)≠0 := by exact_mod_cast (card_pos.mpr ⟨5,hmem⟩).ne'
  change 1-(A.card:ℝ)/S.card-(F.card:ℝ)/S.card=(G.card:ℝ)/S.card
  field_simp
  linarith [show (S.card:ℝ)=A.card+G.card+F.card by exact_mod_cast card]

end

#print axioms gap_seven_gcd
#print axioms gcd_identity_iff_nonresidue
#print axioms few_gcd_exceptions
#print axioms positive_gcd_share_tendsto_half

end ErdosStraus.PrimePositionSevenGCD
