import ErdosStraus.PrimePositionAnyPowerCounts
import ErdosStraus.PrimePositionRatioPairs
import Mathlib.NumberTheory.Multiplicity

namespace ErdosStraus.PrimePositionJointPowerGaps

open Filter Finset PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionBiasProgression
open PrimePositionCRTProduct PrimePositionTwoShiftValuations PrimePositionRatioBase
open PrimePositionThreePowerTower PrimePositionThreePowerDensity PrimePositionElevenBridge
open PrimePositionBiasCylinder PrimePositionRayMass PrimePositionObservedPowers
open PrimePositionAnyPowerCounts
open scoped Topology Classical

private theorem seven : Nat.Prime 7 := by decide
private theorem thirteen : Nat.Prime 13 := by decide
private theorem factors : (91:ℕ).primeFactors={7,13} := by
  change (7*13:ℕ).primeFactors=_
  rw [Nat.primeFactors_mul (by decide) (by decide),seven.primeFactors,thirteen.primeFactors]
  decide
private theorem supp : splitSupport 91={7,13} := by rw [splitSupport,factors]; decide
private theorem split91 : ∀ q∈(91:ℕ).primeFactors,q%3=1 := by simp [factors]
private theorem nonempty91 : (splitSupport 91).Nonempty := by rw [supp]; simp
private theorem fact91 : (91:ℕ).factorization=Finsupp.single 7 1 + Finsupp.single 13 1 := by
  change (7*13:ℕ).factorization=_
  rw [Nat.factorization_mul (by decide) (by decide),seven.factorization,thirteen.factorization]
private theorem red {q : ℕ} (hq : q∈splitSupport 91) : reduced 91 q=1 := by
  rw [supp] at hq
  simp only [mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl <;> norm_num [reduced,supp,fact91,Finsupp.single_apply]

/-- Both endpoint exponents equal k, expressed at the shifted prime itself. -/
def level (t k p : ℕ) : Prop := Base t p ∧
    Exact 7 (2+k) (gap t) p ∧ Exact 13 (2+k) (gap t) p

private theorem exact_edge {t p x q k : ℕ} (qp : q.Prime) (v : (4*91^2:ℕ).factorization q=2)
    (edge : (4*91^2)*x=p+gap t) : Exact q (2+k) (gap t) p ↔ x.factorization q=k := by
  have gp : 0<p+gap t := by unfold gap; positivity
  have hx : x≠0 := by intro z; simp [z] at edge; omega
  unfold Exact
  rw [qp.pow_dvd_iff_le_factorization gp.ne',qp.pow_dvd_iff_le_factorization gp.ne',←edge,
    Nat.factorization_mul (by decide) hx,Finsupp.add_apply,v]
  omega

private theorem top_fact {q : ℕ} (h : q=7 ∨ q=13) : (4*91^2:ℕ).factorization q=2 := by
  rcases h with rfl|rfl <;>
    rw [Nat.factorization_mul (by decide) (by decide),Nat.factorization_pow,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide),fact91] <;>
    norm_num [Finsupp.single_apply]

private theorem level_iff (t k p : ℕ) :
    level t k p ↔ cylinder t (4*91^2) (splitSupport 91) (fun _=>k) p := by
  constructor
  · rintro ⟨⟨pc,four⟩,a,b⟩
    have a' := (pow_dvd_pow 7 (show 2≤2+k by omega)).trans a.1
    have b' := (pow_dvd_pow 13 (show 2≤2+k by omega)).trans b.1
    have dvd : 4*91^2∣p+gap t :=
      (by decide : Nat.Coprime (4*7^2) (13^2)).mul_dvd_of_dvd_of_dvd
        ((by decide : Nat.Coprime 4 (7^2)).mul_dvd_of_dvd_of_dvd four a') b'
    obtain ⟨x,hx⟩ := dvd
    refine ⟨pc,x,hx.symm,?_⟩
    simp only [supp,mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    exact ⟨(exact_edge seven (top_fact (Or.inl rfl)) hx.symm).mp a,
      (exact_edge thirteen (top_fact (Or.inr rfl)) hx.symm).mp b⟩
  · rintro ⟨pc,x,edge,h⟩
    exact ⟨⟨pc,edge ▸ dvd_mul_of_dvd_left (dvd_mul_right 4 (91^2)) x⟩,
      (exact_edge seven (top_fact (Or.inl rfl)) edge).mpr (h 7 (by rw [supp]; simp)),
      (exact_edge thirteen (top_fact (Or.inr rfl)) edge).mpr (h 13 (by rw [supp]; simp))⟩

private def bad (t p : ℕ) : Prop := (p≤gap t ∨ ¬witnesses t (gap t) (4*91^2) p) ∨
    (p.Prime ∧ ¬towerLaw t 4 91 2 p)

private theorem bad_zero (t : ℕ) : Tendsto (primeShare (bad t)) atTop (𝓝 0) :=
  union_zero (union_zero (PrimeMultiplierLaw.prefix_zero _) (missing_density_zero t _ _ (by unfold gap; positivity)))
    (tower_density_zero t 4 91 2 (by decide) (by decide))

private theorem represents {t p : ℕ} (hp : p.Prime) (ok : ¬bad t p) :
    powerCountRows t 91 2 p ↔ ∃ k,level t k p := by
  obtain ⟨wk,law⟩ := not_or.mp ok
  obtain ⟨big,wit⟩ := not_or.mp wk
  have law' : towerLaw t 4 91 2 p := by by_contra h; exact law ⟨hp,h⟩
  rw [power_counts_iff_observations (by decide) (by decide) split91 hp (by omega)
    (Classical.not_not.mp wit),observations_iff_ray (by decide) (by decide) nonempty91 law']
  have odd : ∀ q∈splitSupport 91, Odd (reduced 91 q) := fun q h => by rw [red h]; decide
  constructor
  · rintro ⟨_,m,pc,x,edge,h⟩
    exact ⟨m,(level_iff t m p).mpr ⟨pc,x,edge,fun q hq => by simpa [red hq] using h q hq⟩⟩
  · rintro ⟨m,l⟩
    obtain ⟨pc,x,edge,h⟩ := (level_iff t m p).mp l
    exact ⟨odd,m,pc,x,edge,fun q hq => by simpa [red hq] using h q hq⟩

/-- Exact order of agreement of the two gaps at a prime q. -/
def separation (q s u v : ℕ) : Prop := gap u ≡ gap v [MOD q^s] ∧
    ¬gap u ≡ gap v [MOD q^(s+1)]

private theorem sep_symm {q s u v : ℕ} (h : separation q s u v) : separation q s v u :=
  ⟨h.1.symm,fun h' => h.2 h'.symm⟩

private theorem same_dvd {d u v p : ℕ} (h : gap u ≡ gap v [MOD d]) :
    d∣p+gap u ↔ d∣p+gap v := by
  rw [←Nat.modEq_zero_iff_dvd,←Nat.modEq_zero_iff_dvd]
  exact ⟨fun e => (h.add_left p).symm.trans e,fun e => (h.add_left p).trans e⟩

private theorem common_class {d u v p : ℕ} (hu : d∣p+gap u) (hv : d∣p+gap v) :
    gap u ≡ gap v [MOD d] :=
  Nat.ModEq.add_left_cancel' p ((Nat.modEq_zero_iff_dvd.mpr hu).trans (Nat.modEq_zero_iff_dvd.mpr hv).symm)

private theorem separation_forced {q u v p d e s : ℕ} (sep : separation q s u v)
    (h : Exact q d (gap u) p) (k : Exact q e (gap v) p) (lt : d<e) : d=s := by
  rcases lt_trichotomy d s with low|eq|high
  · exact (h.2 ((same_dvd (p:=p) (sep.1.of_dvd (pow_dvd_pow q low))).mpr
      ((pow_dvd_pow q lt).trans k.1))).elim
  · exact eq
  · exact (sep.2 (common_class ((pow_dvd_pow q high).trans h.1)
      ((pow_dvd_pow q (by omega : s+1≤e)).trans k.1))).elim

/-- Distinct slopes at two gaps force both gap-agreement exponents
to coincide, and their common excess above two equals the lesser depth. -/
theorem unequal_depths {u v p m n a b : ℕ} (ha : separation 7 (2+a) u v)
    (hb : separation 13 (2+b) u v) (left : level u m p) (right : level v n p) (lt : m<n) :
    m=a ∧ m=b := by
  have A := separation_forced ha left.2.1 right.2.1 (by omega)
  have B := separation_forced hb left.2.2 right.2.2 (by omega)
  omega

private theorem from_deeper {q s u v p e : ℕ} (sp : separation q s u v)
    (h : Exact q e (gap v) p) (lt : s<e) : Exact q s (gap u) p :=
  ⟨(same_dvd sp.1).mpr ((pow_dvd_pow q lt.le).trans h.1),fun hi =>
    sp.2 (common_class hi ((pow_dvd_pow q lt).trans h.1))⟩

private theorem level_unique {t m n p : ℕ} (a : level t m p) (b : level t n p) : m=n := by
  rcases lt_trichotomy m n with l|e|g
  · exact (a.2.1.2 ((pow_dvd_pow 7 (by omega : 2+m+1≤2+n)).trans b.2.1.1)).elim
  · exact e
  · exact (b.2.1.2 ((pow_dvd_pow 7 (by omega : 2+n+1≤2+m)).trans a.2.1.1)).elim

private theorem pair_density (k : ℕ) {u v a b : ℕ} (four : gap u ≡ gap v [MOD 4])
    (s7 : separation 7 (2+a) u v) (s13 : separation 13 (2+b) u v) :
    Tendsto (primeShare (fun p => level u k p ∧ level v k p)) atTop
      (𝓝 (jointMass 13 (2+b) (2+k) (2+k) (jointMass 7 (2+a) (2+k) (2+k) (1/4)))) := by
  have A := joint_exact (base_fiber u) seven (by decide)
    (gap_coprime_split seven (by decide) u) (gap_coprime_split seven (by decide) v)
    (by omega) s7.1 s7.2 (by omega : 0<2+k) (by omega : 0<2+k)
  have B := total (joint_exact A thirteen (by decide)
    (gap_coprime_split thirteen (by decide) u) (gap_coprime_split thirteen (by decide) v)
    (by omega) s13.1 s13.2 (by omega : 0<2+k) (by omega : 0<2+k))
  apply B.congr
  intro X
  apply congrArg (fun P => primeShare P X)
  funext p
  apply propext
  have base : Base u p ↔ Base v p := and_congr_right (fun _ => same_dvd four)
  unfold level
  change ((Base u p ∧ _ ∧ _) ∧ _ ∧ _) ↔ _
  tauto

private def diagonal (u v K p : ℕ) : Prop := ∃ m<K, level u m p ∧ level v m p
private def deep (u K p : ℕ) : Prop := ∃ m, level u (K+m) p

private theorem diagonal_density {u v a b : ℕ} (four : gap u ≡ gap v [MOD 4])
    (s7 : separation 7 (2+a) u v) (s13 : separation 13 (2+b) u v) (K : ℕ) :
    Tendsto (primeShare (diagonal u v K)) atTop
      (𝓝 (∑ k∈range K, jointMass 13 (2+b) (2+k) (2+k) (jointMass 7 (2+a) (2+k) (2+k) (1/4)))) := by
  induction K with
  | zero =>
    have eq : primeShare (diagonal u v 0)=fun _=>0 := by funext X; simp [primeShare,diagonal]
    rw [eq,sum_range_zero]
    exact tendsto_const_nhds
  | succ K ih =>
    have h := add_disjoint ih (pair_density K four s7 s13) (by
      rintro p ⟨m,hm,l,_⟩ ⟨h,_⟩
      exact hm.ne (level_unique l h))
    have eq : diagonal u v (K+1)=(fun p => diagonal u v K p ∨ level u K p ∧ level v K p) := by
      funext p
      apply propext
      constructor
      · rintro ⟨m,hm,w⟩
        rcases lt_or_eq_of_le (show m≤K by omega) with small|rfl
        · exact Or.inl ⟨m,small,w⟩
        · exact Or.inr w
      · rintro (⟨m,hm,w⟩|w)
        · exact ⟨m,by omega,w⟩
        · exact ⟨K,by omega,w⟩
    rw [eq,Finset.sum_range_succ]
    exact h

noncomputable def tailMass (K : ℕ) : ℝ := (1/(4*91^2*(91:ℝ)^K))/(1-1/91)

private theorem deep_density (u K : ℕ) : Tendsto (primeShare (deep u K)) atTop (𝓝 (tailMass K)) := by
  have H := ray_density (r:=91) (N:=2) (by decide) (by decide) split91 nonempty91
    (fun _ => K) (fun _=>1) (fun _ _ => Nat.zero_lt_one) u
  have m : (∏ q∈splitSupport 91,(q:ℝ)^K)=91^K := by norm_num [supp,←mul_pow]
  have n : (∏ q∈splitSupport 91,(q:ℝ)^1)=91 := by norm_num [supp]
  rw [m,n] at H
  apply H.congr
  intro X
  apply congrArg (fun P => primeShare P X)
  funext p
  exact propext (by simp [deep,ray,level_iff])

private theorem bound_depth {q a m u v p : ℕ} (sep : separation q (2+a) u v)
    (l : Exact q (2+m) (gap u) p) (r : Exact q (2+m) (gap v) p) : m≤a := by
  by_contra! big
  exact sep.2 (common_class ((pow_dvd_pow q (by omega : 2+a+1≤2+m)).trans l.1)
    ((pow_dvd_pow q (by omega : 2+a+1≤2+m)).trans r.1))

private theorem deep_forces {u v a p : ℕ} (four : gap u ≡ gap v [MOD 4])
    (s7 : separation 7 (2+a) u v) (s13 : separation 13 (2+a) u v)
    (m : ℕ) (h : level u (a+1+m) p) : level v a p :=
  ⟨⟨h.1.1,(same_dvd four).mp h.1.2⟩,from_deeper (sep_symm s7) h.2.1 (by omega),
    from_deeper (sep_symm s13) h.2.2 (by omega)⟩

/-- Exact two-gap joint mass for the multiplier 91 and three positions.
The sum covers equal slopes. Only equal agreement orders allow the two
infinite tails of unequal slopes. -/
noncomputable def jointPowerMass (a b : ℕ) : ℝ :=
  (∑ k∈range (min a b+1), jointMass 13 (2+b) (2+k) (2+k) (jointMass 7 (2+a) (2+k) (2+k) (1/4))) +
    if a=b then 2*tailMass (a+1) else 0

private theorem joint_levels {u v a b : ℕ} (four : gap u ≡ gap v [MOD 4])
    (s7 : separation 7 (2+a) u v) (s13 : separation 13 (2+b) u v) :
    Tendsto (primeShare (fun p => (∃ m,level u m p) ∧ ∃ n,level v n p)) atTop
      (𝓝 (jointPowerMass a b)) := by
  let K := min a b+1
  have diag := diagonal_density four s7 s13 K
  have same {m p : ℕ} (l : level u m p) (r : level v m p) : diagonal u v K p :=
    ⟨m,Nat.lt_succ_of_le (le_min (bound_depth s7 l.2.1 r.2.1) (bound_depth s13 l.2.2 r.2.2)),l,r⟩
  have unpack {p : ℕ} (h : diagonal u v K p) : (∃ m,level u m p) ∧ ∃ n,level v n p := by
    obtain ⟨m,_,l,r⟩ := h
    exact ⟨⟨_,l⟩,_,r⟩
  by_cases eq : a=b
  · subst b
    have k : K=a+1 := by simp [K]
    have tails := add_disjoint (deep_density u (a+1)) (deep_density v (a+1)) (by
      rintro p ⟨m,l⟩ ⟨n,r⟩
      have d := level_unique (deep_forces four s7 s13 m l) r
      omega)
    have full := add_disjoint diag tails (by
      rintro p ⟨m,hm,l,r⟩ (⟨n,l'⟩|⟨n,r'⟩)
      · have := level_unique l l'; omega
      · have := level_unique r r'; omega)
    have eqMass : jointPowerMass a a =
        (∑ i∈range K, jointMass 13 (2+a) (2+i) (2+i) (jointMass 7 (2+a) (2+i) (2+i) (1/4))) +
          (tailMass (a+1)+tailMass (a+1)) := by simp [jointPowerMass,K,two_mul]
    rw [eqMass]
    apply full.congr
    intro X
    apply congrArg (fun P => primeShare P X)
    funext p
    apply propext
    constructor
    · rintro (d|⟨m,l⟩|⟨m,r⟩)
      · exact unpack d
      · exact ⟨⟨_,l⟩,_,deep_forces four s7 s13 m l⟩
      · exact ⟨⟨_,deep_forces four.symm (sep_symm s7) (sep_symm s13) m r⟩,_,r⟩
    · rintro ⟨⟨m,l⟩,n,r⟩
      rcases lt_trichotomy m n with low|eq|high
      · obtain ⟨rfl,_⟩ := unequal_depths s7 s13 l r low
        exact Or.inr (Or.inr ⟨n-(m+1),(by simpa [Nat.add_sub_of_le low] using r)⟩)
      · subst n; exact Or.inl (same l r)
      · obtain ⟨rfl,_⟩ := unequal_depths (sep_symm s7) (sep_symm s13) r l high
        exact Or.inr (Or.inl ⟨m-(n+1),(by simpa [Nat.add_sub_of_le high] using l)⟩)
  · rw [jointPowerMass,if_neg eq,add_zero]
    apply diag.congr
    intro X
    apply congrArg (fun P => primeShare P X)
    funext p
    apply propext
    refine ⟨unpack,?_⟩
    rintro ⟨⟨m,l⟩,n,r⟩
    rcases lt_trichotomy m n with low|same'|high
    · obtain ⟨u',v'⟩ := unequal_depths s7 s13 l r low
      exact (eq (u'.symm.trans v')).elim
    · subst n; exact same l r
    · obtain ⟨u',v'⟩ := unequal_depths (sep_symm s7) (sep_symm s13) r l high
      exact (eq (u'.symm.trans v')).elim

theorem joint_power_density {u v a b : ℕ} (four : gap u ≡ gap v [MOD 4])
    (s7 : separation 7 (2+a) u v) (s13 : separation 13 (2+b) u v) :
    Tendsto (primeShare (fun p => powerCountRows u 91 2 p ∧ powerCountRows v 91 2 p)) atTop
      (𝓝 (jointPowerMass a b)) := by
  apply transfer (joint_levels four s7 s13) (union_zero (bad_zero u) (bad_zero v))
  intro p hp ok
  obtain ⟨a,b⟩ := not_or.mp ok
  exact and_congr (represents hp a) (represents hp b)

/-- The common admissible class at the three displayed gaps. -/
def eligible (p : ℕ) : Prop := p%3=2 ∧ 4*91^2∣p+3

private theorem eligible_mass : Tendsto (primeShare eligible) atTop (𝓝 (1/26208)) := by
  have H := cylinder_density 0 (4*91^2) (by decide) ∅ (empty_subset _) (fun _=>0)
  have tot : (4*91^2).totient=13104 := by
    change ((4*7^2)*13^2).totient=_
    rw [Nat.totient_mul (by decide),Nat.totient_mul (by decide),Nat.totient_prime_pow_succ seven,
      Nat.totient_prime_pow_succ thirteen]
    decide
  rw [prod_empty,mul_one,tot] at H
  norm_num at H
  apply H.congr
  intro X
  apply congrArg (fun P => primeShare P X)
  funext p
  apply propext
  change (p%3=2 ∧ ∃ x : ℕ, (4*91^2)*x=p+3 ∧ _) ↔ _
  simp [eligible,dvd_def,eq_comm]

/-- The marginal conditional probability on this same admissible class is
four fifths at each gap congruent to three modulo the top numerator. -/
theorem single_gap {t : ℕ} (align : gap t ≡ 3 [MOD 4*91^2]) :
    Tendsto (relative (fun p => powerCountRows t 91 2 p ∧ eligible p) eligible) atTop (𝓝 (4/5)) := by
  have H := power_count_rows_density (r:=91) (N:=2) (by decide) (by decide) split91 nonempty91 t
  have odd : ∀ q∈splitSupport 91, Odd (reduced 91 q) := fun _ hq => by rw [red hq]; decide
  rw [if_pos odd] at H
  have A : (∏ q∈splitSupport 91,(q:ℝ)^(reduced 91 q/2))=1 :=
    prod_eq_one (fun _ hq => by simp [red hq])
  have B : (∏ q∈splitSupport 91,(q:ℝ)^(reduced 91 q))=91 := by
    calc _ = ∏ q∈splitSupport 91,(q:ℝ) := prod_congr rfl (fun _ h => by simp [red h])
         _ = _ := by norm_num [supp]
  rw [A,B] at H
  have sub {p : ℕ} (h : powerCountRows t 91 2 p) : eligible p := by
    obtain ⟨pc,x,e,_⟩ := h
    exact ⟨pc, Nat.modEq_zero_iff_dvd.mp ((align.add_left p).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr (show 4*91^2∣p+gap t from ⟨x,e.symm⟩)))⟩
  have eq : (fun p => powerCountRows t 91 2 p ∧ eligible p)=powerCountRows t 91 2 := by
    funext p
    exact propext ⟨And.left,fun h => ⟨h,sub h⟩⟩
  rw [eq]
  convert relative_limit (by norm_num : (1/26208:ℝ)≠0) H eligible_mass using 2
  norm_num

set_option exponentiation.threshold 4000
set_option maxRecDepth 12000

/-- The first pair of gaps has negative association. -/
theorem negative_association :
    Tendsto (relative (fun p => powerCountRows 0 91 2 p ∧ powerCountRows 546 91 2 p) eligible)
      atTop (𝓝 (283/455)) := by
  have H := joint_power_density (u:=0) (v:=546) (a:=0) (b:=0) (by decide)
    (by unfold separation; decide) (by unfold separation; decide)
  have M : jointPowerMass 0 0=283/11924640 := by
    norm_num [jointPowerMass,jointMass,tailMass]
  rw [M] at H
  convert relative_limit (by norm_num : (1/26208:ℝ)≠0) H eligible_mass using 2
  norm_num

/-- The second pair of gaps has positive association, with unchanged marginals. -/
theorem positive_association :
    Tendsto (relative (fun p => powerCountRows 0 91 2 p ∧ powerCountRows 3822 91 2 p) eligible)
      atTop (𝓝 (66/91)) := by
  have H := joint_power_density (u:=0) (v:=3822) (a:=1) (b:=0) (by decide)
    (by unfold separation; decide) (by unfold separation; decide)
  have M : jointPowerMass 1 0=11/397488 := by norm_num [jointPowerMass,jointMass,tailMass]
  rw [M] at H
  convert relative_limit (by norm_num : (1/26208:ℝ)≠0) H eligible_mass using 2
  norm_num

private theorem local_shift (q s k : ℕ) (d : ℝ) :
    jointMass q (s+1) (k+1) (k+1) d=jointMass q s k k d/q := by
  simp only [jointMass,if_true,Nat.add_lt_add_iff_right,Nat.add_right_cancel_iff]
  split_ifs <;> simp [pow_succ,div_div,mul_assoc]

private theorem local_linear (q s k : ℕ) (d c : ℝ) :
    jointMass q s k k (d/c)=jointMass q s k k d/c := by
  unfold jointMass
  split_ifs <;> ring

private noncomputable def entry (a b k : ℕ) : ℝ :=
  jointMass 13 (2+b) (2+k) (2+k) (jointMass 7 (2+a) (2+k) (2+k) (1/4))

private theorem entry_shift (a b k : ℕ) :
    entry (a+1) (b+1) (k+1)=entry a b k / 91 := by
  unfold entry
  simp only [←Nat.add_assoc,local_shift,local_linear]
  ring

private theorem mass_shift (a b : ℕ) :
    jointPowerMass (a+1) (b+1)=1/33124+jointPowerMass a b/91 := by
  change (∑ k∈range (min (a+1) (b+1)+1), entry (a+1) (b+1) k) + _ =
    1/33124 + ((∑ k∈range (min a b+1),entry a b k) + _)/91
  rw [show min (a+1) (b+1)=min a b+1 by omega,Finset.sum_range_succ']
  simp_rw [entry_shift]
  rw [←Finset.sum_div]
  have zero : entry (a+1) (b+1) 0=1/33124 := by
    norm_num [entry,jointMass,show 2<2+(a+1) by omega,show 2<2+(b+1) by omega]
  rw [zero]
  change _ + (if a+1=b+1 then 2*tailMass (a+1+1) else 0) =
    1/33124+(_+(if a=b then 2*tailMass (a+1) else 0))/91
  by_cases h : a=b
  · simp only [h,if_true,tailMass,pow_succ]
    ring
  · simp only [Nat.add_right_cancel_iff,h,if_false,add_zero]
    ring

/-- After conditioning on the common endpoint class, the discrepancy
from perfect agreement has just three constants and a geometric factor. -/
theorem correlation_formula (a b : ℕ) :
    26208 * jointPowerMass a b = 4/5 -
      (if a=b then 81 else if a<b then 64 else 34)/(455*(91:ℝ)^min a b) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => norm_num [jointPowerMass,jointMass,tailMass]
    | succ b => norm_num [jointPowerMass,jointMass,tailMass,show 2<2+(b+1) by omega]
  | succ a ih =>
    cases b with
    | zero => norm_num [jointPowerMass,jointMass,tailMass,show 2<2+(a+1) by omega]
    | succ b =>
      rw [mass_shift,show min (a+1) (b+1)=min a b+1 by omega,pow_succ]
      simp only [Nat.add_lt_add_iff_right,Nat.add_right_cancel_iff]
      linear_combination (ih b)/91

/-- Negative association occurs precisely for minimal agreement in both
prime directions. Every other pair gives strictly positive association. -/
theorem association_sign (a b : ℕ) :
    (26208*jointPowerMass a b < (4/5:ℝ)^2 ↔ a=0 ∧ b=0) ∧
    ((4/5:ℝ)^2 < 26208*jointPowerMass a b ↔ 0<a ∨ 0<b) := by
  rw [correlation_formula]
  rcases a with _|a <;> rcases b with _|b
  · norm_num
  · norm_num
  · norm_num
  · have big : (91:ℝ)≤91^min (a+1) (b+1) := by
      calc (91:ℝ)=91^1 := by ring
           _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have frac : (if a+1=b+1 then (81:ℝ) else if a+1<b+1 then 64 else 34) /
        (455*91^min (a+1) (b+1)) < 4/25 := by
      apply (div_lt_iff₀ (by positivity)).mpr
      split_ifs <;> linarith
    norm_num at *
    constructor <;> linarith

private def step : ℕ := 3^546

private theorem orbit_gap (i : ℕ) : gap (546*i)=3*step^i := by
  change 3^(546*i+1)=3*(3^546)^i
  rw [pow_succ,pow_mul,mul_comm]

private theorem orbit_class (i : ℕ) : gap (546*i) ≡ 3 [MOD 4*91^2] := by
  rw [orbit_gap]
  have unit : step ≡ 1 [MOD 4*91^2] := by decide
  simpa using (unit.pow i).mul_left 3

private theorem orbit_sep {q : ℕ} (hp : q.Prime) (ho : Odd q) (unit : ¬q∣3)
    (two : q^2∣step-1 ∧ ¬q^3∣step-1) (i d : ℕ) (hd : 0<d) :
    separation q (2+d.factorization q) (546*i) (546*(i+d)) := by
  have nz : ¬q∣step := fun dv => unit (hp.dvd_of_dvd_pow dv)
  have lte := Nat.emultiplicity_pow_sub_pow hp ho (x:=step) (y:=1)
    ((dvd_pow_self q (by decide : 2≠0)).trans two.1) nz d
  have val : emultiplicity q d=(d.factorization q:ℕ∞) := by
    apply emultiplicity_eq_coe.mpr
    simp [hp.pow_dvd_iff_le_factorization hd.ne']
  have stepval : emultiplicity q (step-1)=(2:ℕ∞) := (emultiplicity_eq_coe (n:=2)).mpr two
  simp only [one_pow,stepval,val] at lte
  have leftpos : ¬q∣3*step^i := fun dv => ((hp.dvd_mul.mp dv).elim unit
    (fun h => nz (hp.dvd_of_dvd_pow h)))
  have order : gap (546*i)≤gap (546*(i+d)) := by
    rw [orbit_gap,orbit_gap,pow_add,←mul_assoc]
    exact Nat.le_mul_of_pos_right _ (pow_pos (by decide) d)
  have diff : gap (546*(i+d))-gap (546*i)=(3*step^i)*(step^d-1) := by
    rw [orbit_gap,orbit_gap,pow_add,Nat.mul_sub_left_distrib,mul_one,mul_assoc]
  rw [separation,Nat.modEq_iff_dvd' order,Nat.modEq_iff_dvd' order,diff]
  apply emultiplicity_eq_coe.mp
  rw [emultiplicity_mul hp.prime,emultiplicity_eq_zero.mpr leftpos,zero_add,lte]
  simp

/-- Conditional probability on the common endpoint progression for every
positive lag d and every starting position in the regularly spaced gap orbit. -/
noncomputable def lagMass (d : ℕ) : ℝ :=
  let a := d.factorization 7
  let b := d.factorization 13
  4/5 - (if a=b then 81 else if a<b then 64 else 34)/(455*(91:ℝ)^min a b)

theorem orbit_joint_density (i d : ℕ) (hd : 0<d) :
    Tendsto (relative (fun p => powerCountRows (546*i) 91 2 p ∧
      powerCountRows (546*(i+d)) 91 2 p) eligible) atTop (𝓝 (lagMass d)) := by
  have four : gap (546*i) ≡ gap (546*(i+d)) [MOD 4] :=
    ((orbit_class i).trans (orbit_class (i+d)).symm).of_dvd (dvd_mul_right 4 _)
  have den := joint_power_density four
    (orbit_sep seven (by decide) (by decide) (by decide) i d hd)
    (orbit_sep thirteen (by decide) (by decide) (by decide) i d hd)
  have rel := relative_limit (by norm_num : (1/26208:ℝ)≠0) den eligible_mass
  have eq : jointPowerMass (d.factorization 7) (d.factorization 13)/(1/26208)=lagMass d := by
    rw [←show 26208*jointPowerMass (d.factorization 7) (d.factorization 13) = lagMass d
      from correlation_formula _ _]
    ring
  rwa [eq] at rel

/-- Dependence persists on the unbounded lags coprime to 91. -/
theorem coprime_lag {d : ℕ} (cop : d.Coprime 91) : lagMass d=283/455 := by
  have a : ¬7∣d := seven.coprime_iff_not_dvd.mp (cop.symm.coprime_dvd_left (by decide : 7∣91))
  have b : ¬13∣d := thirteen.coprime_iff_not_dvd.mp (cop.symm.coprime_dvd_left (by decide : 13∣91))
  norm_num [lagMass,Nat.factorization_eq_zero_of_not_dvd a,Nat.factorization_eq_zero_of_not_dvd b]

/-- Along lags 91^k the probability that both rows qualify tends to
their single-row probability, with an explicit geometric defect. -/
theorem power_lag (k : ℕ) : lagMass (91^k)=4/5-81/(455*(91:ℝ)^k) := by
  simp [lagMass,Nat.factorization_pow,fact91,smul_eq_mul,Finsupp.single_apply]

/-- The limiting joint frequencies at a fixed lag have no further limit
as the lag tends to infinity. Two arithmetic progressions keep them apart. -/
theorem no_lag_limit (c : ℝ) : ¬ Tendsto lagMass atTop (𝓝 c) := by
  intro h
  have along (a : ℕ) (z : ℝ) (fixed : ∀ k : ℕ, lagMass (91*k+a)=z) : z=c := by
    have grow : Tendsto (fun k : ℕ => 91*k+a) atTop atTop := by
      apply tendsto_atTop.2
      intro l
      filter_upwards [eventually_ge_atTop l] with k hk
      omega
    have v := (h.comp grow).congr (fun k => fixed k)
    exact tendsto_nhds_unique tendsto_const_nhds v
  have low := along 1 (283/455) (fun k => coprime_lag (by
    rw [Nat.coprime_comm]
    simp [Nat.coprime_add_mul_left_left,Nat.mul_comm]))
  have high := along 7 (66/91) (fun k => by
    have positive : 0<(91*k+7).factorization 7 :=
      (seven.dvd_iff_one_le_factorization (by omega)).mp (by omega)
    have zero : (91*k+7).factorization 13=0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
    norm_num [lagMass,zero,positive.ne'])
  linarith

#print axioms unequal_depths
#print axioms joint_power_density
#print axioms single_gap
#print axioms negative_association
#print axioms positive_association
#print axioms correlation_formula
#print axioms association_sign
#print axioms orbit_joint_density
#print axioms coprime_lag
#print axioms power_lag
#print axioms no_lag_limit
end ErdosStraus.PrimePositionJointPowerGaps
