import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic

namespace ErdosStraus.PrimePositionUnweight

open Finset Filter Real

/-- Bounds at one cutoff. Above X/log² X, the weight log n differs
from log X by at most 2 log log X. The remaining integers contribute
at most 1/log X + log X/X to the normalized unweighted count. -/
private theorem cutoff_bounds (S : ℕ → Prop) [DecidablePred S]
    (hS : ∀ n, S n → 2 ≤ n) (X : ℕ) (hX : 1<X)
    (hd : 0 < 1-2*(log (log (X:ℝ))/log X)) :
    (∑ n ∈ (range X).filter S, log n) / X ≤
      (((range X).filter S).card:ℝ)*log X / X ∧
    (((range X).filter S).card:ℝ)*log X / X ≤
      (∑ n ∈ (range X).filter S, log n) / X / (1-2*(log (log X)/log X)) +
        1/log X + log X/X := by
  classical
  let F := (range X).filter S
  let w := log (X:ℝ)
  let d := 1-2*(log w/w)
  let t := (X:ℝ)/w^2
  let A := F.filter fun n : ℕ => (n:ℝ)<t
  let B := F.filter fun n : ℕ => ¬(n:ℝ)<t
  have hx : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hw : 0<w := log_pos (by exact_mod_cast hX)
  have ht : 0<t := div_pos hx (sq_pos_of_pos hw)
  have positive {n : ℕ} (hn : n∈F) : 1≤(n:ℝ) := by
    exact_mod_cast (show 1≤n from (by omega : 1≤2).trans (hS n (mem_filter.mp hn).2))
  constructor
  · apply div_le_div_of_nonneg_right _ hx.le
    calc
      _ ≤ ∑ _ ∈ F, w := sum_le_sum fun n hn =>
        log_le_log (lt_of_lt_of_le zero_lt_one (positive hn))
          (by exact_mod_cast (mem_range.mp (mem_filter.mp hn).1).le)
      _ = _ := by simp [F,w]
  have hsm : (A.card:ℝ) ≤ t+1 := by
    have sub : A ⊆ range ⌈t⌉₊ := fun n hn => mem_range.mpr (Nat.lt_ceil.mpr (mem_filter.mp hn).2)
    exact (show (A.card:ℝ)≤(⌈t⌉₊:ℕ) by exact_mod_cast (card_le_card sub).trans_eq (card_range _)).trans
      (Nat.ceil_lt_add_one ht.le).le
  have small : (A.card:ℝ)*w/X ≤ 1/w+w/X := calc
    _ ≤ (t+1)*w/X := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsm hw.le) hx.le
    _ = _ := by dsimp [t]; field_simp
  have htlog : w*d = log t := by
    rw [show log t = w-2*log w by simp [t,w,log_div hx.ne' (pow_ne_zero 2 hw.ne'),log_pow]]
    dsimp [d]
    field_simp
  have bound : (B.card:ℝ)*(w*d) ≤ ∑ n ∈ F, log n := calc
    _ = ∑ _ ∈ B, w*d := by simp
    _ ≤ ∑ n ∈ B, log n := sum_le_sum fun n hn => htlog ▸ log_le_log ht (le_of_not_gt (mem_filter.mp hn).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun n hn _ => log_nonneg (positive hn)
  have large : (B.card:ℝ)*w/X ≤ (∑ n ∈ F, log n)/X/d := by
    apply (le_div_iff₀ hd).mpr
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hx.le
    simpa only [mul_assoc] using bound
  have card : (A.card:ℝ)+(B.card:ℝ)=F.card := by
    exact_mod_cast (filter_card_add_filter_neg_card_eq_card (s:=F) (fun n : ℕ => (n:ℝ)<t))
  change (F.card:ℝ)*w/X ≤ (∑ n ∈ F, log n)/X/d + 1/w+w/X
  rw [← card,add_mul,add_div]
  linarith only [small,large]

/-- Deweight a logarithmically weighted counting asymptotic. The predicate
may be any set of integers above one, including a prime residue class. -/
theorem unweight_prime_sum (S : ℕ → Prop) [DecidablePred S] (hS : ∀ n, S n → 2≤n)
    {c : ℝ} (hθ : Tendsto (fun X : ℕ => (∑ n ∈ (range X).filter S, log n) / X)
      atTop (nhds c)) :
    Tendsto (fun X : ℕ => (((range X).filter S).card : ℝ) * log X / X)
      atTop (nhds c) := by
  have hlog : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrat : Tendsto (fun x : ℝ => log x/x) atTop (nhds 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hr : Tendsto (fun X : ℕ => log (log (X:ℝ))/log X) atTop (nhds 0) := hrat.comp hlog
  have hd : Tendsto (fun X : ℕ => 1-2*(log (log (X:ℝ))/log X)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=(2:ℝ))).mul hr)
  have hi : Tendsto (fun X : ℕ => 1/log (X:ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop hlog
  have ht : Tendsto (fun X : ℕ => log (X:ℝ)/X) atTop (nhds 0) :=
    hrat.comp tendsto_natCast_atTop_atTop
  have hbounds := (eventually_ge_atTop (2:ℕ)).and (hd.eventually_const_lt (by norm_num : (0:ℝ)<1))
  have hboth := hbounds.mono fun X h => cutoff_bounds S hS X (by omega) h.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hθ
    (by simpa using (((hθ.div hd one_ne_zero).add hi).add ht))
    (hboth.mono fun _ h => h.1) (hboth.mono fun _ h => h.2)

#print axioms unweight_prime_sum

end ErdosStraus.PrimePositionUnweight
