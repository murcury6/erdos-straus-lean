import ErdosStraus.PrimePositionAPCount
import ErdosStraus.PrimeDensityDiagonal

namespace ErdosStraus.PrimePositionResidueDensity

open Filter Finset PrimeDensityDiagonal
open scoped Classical Topology
noncomputable section

def sample (P : ℕ → Prop) (X : ℕ) : Finset ℕ :=
  (range X).filter fun n => n.Prime ∧ P n

private theorem mass (P : ℕ → Prop) (X : ℕ) :
    primeShare P X = ((sample P X).card : ℝ) / (((range X).filter Nat.Prime).card : ℝ) := by
  have h : {p : ℕ | p<X ∧ p.Prime ∧ P p} = ↑(sample P X) := by ext p; simp [sample]
  simp [primeShare,h]

private theorem single_class {q a : ℕ} (hq : 0<q) (ha : a<q) (hc : a.Coprime q) :
    Tendsto (primeShare (fun n => n%q=a)) atTop (𝓝 (q.totient:ℝ)⁻¹) := by
  letI : NeZero q := ⟨hq.ne'⟩
  let w (X : ℕ) := Real.log X / X
  have hnum : Tendsto (fun X => ((sample (fun n => n%q=a) X).card : ℝ) * w X)
      atTop (𝓝 (q.totient:ℝ)⁻¹) := by
    apply (PrimePositionAPCount.count_in_class (a:ZMod q) ((ZMod.isUnit_iff_coprime ..).mpr hc)).congr
    intro X
    have hr (n : ℕ) : (n:ZMod q)=(a:ℕ) ↔ n%q=a := by
      rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ha]
    rw [mul_div_assoc]
    apply congrArg (fun s : Finset ℕ => (s.card:ℝ)*w X)
    ext n
    simp only [sample,mem_filter,hr]
  have hden : Tendsto (fun X : ℕ => ((((range X).filter Nat.Prime).card : ℝ)*w X))
      atTop (𝓝 1) := by
    simpa [w,mul_div_assoc,Subsingleton.elim (α:=ZMod 1) _ (1:ZMod 1)] using
      PrimePositionAPCount.count_in_class (1:ZMod 1) isUnit_one
  have h := hnum.div hden (by norm_num)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with X hX
  rw [mass]
  apply mul_div_mul_right
  exact (div_pos (Real.log_pos (by exact_mod_cast (show 1<X by omega))) (by positivity)).ne'

/-- A finite union of reduced classes has its ordinary relative prime density. -/
theorem classes {q : ℕ} (hq : 0<q) (R : Finset ℕ)
    (hr : ∀ a∈R, a<q ∧ a.Coprime q) :
    Tendsto (primeShare (fun n => n%q∈R)) atTop (𝓝 ((R.card:ℝ)/q.totient)) := by
  have lim := tendsto_finset_sum R (fun a ha => single_class hq (hr a ha).1 (hr a ha).2)
  simp only [sum_const,nsmul_eq_mul,← div_eq_mul_inv] at lim
  apply lim.congr
  intro X
  simp only [mass,← Finset.sum_div]
  apply congrArg (fun x : ℝ => x / (((range X).filter Nat.Prime).card : ℝ))
  have partition (S : ℕ → Prop) [DecidablePred S] :
      sample S X = ((range X).filter Nat.Prime).filter S := by
    ext n
    simp [sample,and_assoc]
  have cardEq : (∑ a∈R, (sample (fun n => n%q=a) X).card) =
      (sample (fun n => n%q∈R) X).card := by
    simp_rw [partition]
    exact sum_card_fiberwise_eq_card_filter _ R (fun n => n%q)
  exact_mod_cast cardEq

private theorem compare {P Q E : ℕ → Prop} (h : ∀ p, p.Prime → P p → Q p ∨ E p) (X : ℕ) :
    primeShare P X ≤ primeShare Q X + primeShare E X := by
  have inc : sample P X ⊆ sample Q X ∪ sample E X := by
    intro p hp
    obtain ⟨hi,hp,hP⟩ := mem_filter.mp hp
    rcases h p hp hP with hQ|hE
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hp,hQ⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,hp,hE⟩)
  simp only [mass,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_le_card inc).trans (card_union_le ..)

/-- Predicates that agree off a relative-density-zero set have the same prime density. -/
theorem transfer {P Q E : ℕ → Prop} {c : ℝ} (hQ : Tendsto (primeShare Q) atTop (𝓝 c))
    (hE : Tendsto (primeShare E) atTop (𝓝 0))
    (h : ∀ p, p.Prime → ¬ E p → (P p ↔ Q p)) : Tendsto (primeShare P) atTop (𝓝 c) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hQ.sub hE)
    (by simpa using hQ.add hE)
  · apply Eventually.of_forall
    intro X
    apply sub_le_iff_le_add.mpr
    exact compare (fun p hp hq => or_iff_not_imp_right.mpr (fun he => (h p hp he).mpr hq)) X
  · exact Eventually.of_forall (compare (fun p hp hP =>
      or_iff_not_imp_right.mpr (fun he => (h p hp he).mp hP)))

theorem union_zero {P Q : ℕ → Prop} (hp : Tendsto (primeShare P) atTop (𝓝 0))
    (hq : Tendsto (primeShare Q) atTop (𝓝 0)) :
    Tendsto (primeShare (fun p => P p ∨ Q p)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hp.add hq)
  · exact Eventually.of_forall fun X => by rw [mass]; positivity
  · exact Eventually.of_forall (compare (fun _ _ h => h))

/-- Conditional frequency, with the numerator predicate specified independently. -/
def relative (P Q : ℕ → Prop) (X : ℕ) : ℝ :=
  ((sample P X).card : ℝ) / (sample Q X).card

theorem relative_limit {P Q : ℕ → Prop} {a b : ℝ} (hb : b≠0)
    (hP : Tendsto (primeShare P) atTop (𝓝 a)) (hQ : Tendsto (primeShare Q) atTop (𝓝 b)) :
    Tendsto (relative P Q) atTop (𝓝 (a/b)) := by
  apply (hP.div hQ hb).congr'
  filter_upwards [eventually_ge_atTop (3:ℕ)] with X hX
  have pos : 0<(((range X).filter Nat.Prime).card:ℝ) := by
    exact_mod_cast card_pos.mpr ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩
  simp only [Pi.div_apply,mass,relative]
  exact div_div_div_cancel_right₀ pos.ne' _ _

#print axioms classes
#print axioms transfer
#print axioms union_zero
#print axioms relative_limit
end
end ErdosStraus.PrimePositionResidueDensity
