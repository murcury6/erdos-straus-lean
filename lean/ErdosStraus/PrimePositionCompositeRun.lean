import ErdosStraus.PrimePositionMarkedRun
import ErdosStraus.PrimePositionRuns
import ErdosStraus.PrimePositionWindowModulus
import Mathlib.Data.Nat.ChineseRemainder

namespace ErdosStraus.PrimePositionCompositeRun

open Finset PrimePositionCounts PrimePositionRuns

/-- The marker at index i is congruent to minus one modulo every divisor of F. -/
def tag (F i : ℕ) : ℕ := F*(i+1)-1

private theorem tag_succ {F : ℕ} (hf : 0<F) (i : ℕ) : tag F i+1=F*(i+1) := by
  have : 0<F*(i+1) := Nat.mul_pos hf (by omega)
  unfold tag
  omega

private theorem tag_cop {F : ℕ} (hf : 0<F) (i : ℕ) : (tag F i).Coprime F := by
  apply Nat.coprime_of_dvd'
  intro q _ hd hq
  have dz : q∣F*(i+1) := hq.trans (dvd_mul_right ..)
  rw [←tag_succ hf] at dz
  exact (Nat.dvd_add_iff_right hd).mpr dz

private theorem tag_pair {F N : ℕ} (hf : 0<F) (div : ∀ d, 0<d → d≤N → d∣F)
    (i j : ℕ) (hi : i<N) (hj : j<N) (hne : i≠j) : (tag F i).Coprime (tag F j) := by
  have forward (i j : ℕ) (hlt : i<j) (hb : j<N) : (tag F i).Coprime (tag F j) := by
    apply Nat.coprime_of_dvd
    intro q pr di dj
    have diff : tag F j = tag F i+F*(j-i) := by
      have e : F*(j+1)=F*(i+1)+F*(j-i) := by
        rw [←Nat.mul_add,show i+1+(j-i)=j+1 by omega]
      have e1 := tag_succ hf i
      have e2 := tag_succ hf j
      omega
    rw [diff] at dj
    have dq := (Nat.dvd_add_iff_right di).mpr dj
    have nF : ¬q∣F := fun qF =>
      (Nat.not_coprime_of_dvd_of_dvd pr.one_lt di qF) (tag_cop hf i)
    have qdiff := (pr.dvd_mul.mp dq).resolve_left nF
    exact nF (qdiff.trans (div _ (by omega) (by omega)))
  rcases lt_or_gt_of_ne hne with h|h
  · exact forward i j h hj
  · exact (forward j i h hi).symm

/-- An explicit CRT modulus for an H-gap window with m ternary marks per gap. -/
def modulus (H m M : ℕ) : ℕ :=
  let N := (H+1)*(m+1)
  let F := 2*M*commonModulus (N+2)
  F*∏ i∈range N, tag F i

/-- Finite bound for the guaranteed residue class. -/
theorem modulus_le_factorial (H m M : ℕ) :
    let N := (H+1)*(m+1)
    let F := 2*M*commonModulus (N+2)
    modulus H m M ≤ F^(N+1)*N.factorial := by
  dsimp only
  let N := (H+1)*(m+1)
  let F := 2*M*commonModulus (N+2)
  change F*(∏ i∈range N, tag F i) ≤ F^(N+1)*N.factorial
  calc
    _ ≤ F*(∏ i∈range N, F*(i+1)) := Nat.mul_le_mul_left F
      (Finset.prod_le_prod' (fun i _ => Nat.sub_le (F*(i+1)) 1))
    _ = _ := by rw [prod_mul_distrib,prod_const,card_range,prod_range_add_one_eq_factorial,pow_succ]; ring

theorem modulus_le_power (H m M : ℕ) :
    let N := (H+1)*(m+1)
    let F := 2*M*commonModulus (N+2)
    modulus H m M ≤ (F*(N+1))^(N+1) := by
  dsimp only
  let N := (H+1)*(m+1)
  let F := 2*M*commonModulus (N+2)
  change F*(∏ i∈range N, tag F i) ≤ (F*(N+1))^(N+1)
  calc
    _ ≤ (F*(N+1))*(∏ _i∈range N, F*(N+1)) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        (Finset.prod_le_prod' fun i hi => (Nat.sub_le _ 1).trans
          (Nat.mul_le_mul_left F (by have := mem_range.mp hi; omega)))
    _ = _ := by simp [pow_succ,mul_comm]

/-- Every prime in one reduced residue class of the stated, explicitly computed
modulus has the full signed ternary multiplicity throughout the window. -/
theorem explicit_modulus_run (H m M : ℕ) (hM : 0<M) :
    0<modulus H m M ∧ ∃ a : ℕ, a.Coprime (modulus H m M) ∧
      ∀ p : ℕ, p.Prime → p ≡ a [MOD modulus H m M] →
        p ≡ 1 [MOD M] ∧ ∀ k j : ℕ, 2≤k → 0<j → 4≤k*j → k*j≤H+1 →
          typeICount k p (p/k+j) = 2*typeIICount k p (p/k+j) ∧
          (3:ℤ)^m - (-1)^m ≤ 4*(typeIICount k p (p/k+j):ℤ) := by
  classical
  let N := (H+1)*(m+1)
  let F := 2*M*commonModulus (N+2)
  let G := ∏ i∈range N, tag F i
  let gap (i : ℕ) := i%(H+1)+1
  have hN : H+1≤N := by dsimp [N]; exact Nat.le_mul_of_pos_right _ (by omega)
  have Lpos : 0<commonModulus (N+2) :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ => Nat.succ_ne_zero i)
  have fpos : 0<F := by dsimp [F]; positivity
  have divides (d : ℕ) (hd : 0<d) (hb : d≤N+2) : d∣F := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    exact (Finset.dvd_lcm (f:=fun i : ℕ => i+1) (mem_range.mpr (by omega : i<N+2))).trans
      (dvd_mul_left (commonModulus (N+2)) (2*M))
  have fbig : N+2≤F := Nat.le_of_dvd fpos (divides _ (by omega) le_rfl)
  have tagbig (i : ℕ) : N+1≤tag F i := by
    have small : F≤F*(i+1) := Nat.le_mul_of_pos_right F (Nat.succ_pos i)
    have := tag_succ fpos i
    omega
  have gapbounds (i : ℕ) : 0<gap i ∧ gap i≤H+1 := by
    have small : i%(H+1)<H+1 := Nat.mod_lt i (Nat.succ_pos H)
    dsimp [gap]
    omega
  have tagpos (i : ℕ) : 0<tag F i := by have := tagbig i; omega
  have cop (i j : ℕ) (hi : i<N) (hj : j<N) (ne : i≠j) :=
    tag_pair fpos (N:=N) (fun d hd hb => divides d hd (by omega)) i j hi hj ne
  let b := Nat.chineseRemainderOfFinset (fun i => tag F i-gap i) (tag F) (range N)
    (fun i _ => (tagpos i).ne') (fun i hi j hj ne => cop i j (mem_range.mp hi) (mem_range.mp hj) ne)
  have bcop : b.val.Coprime G := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    have gd := divides _ (gapbounds i).1 (by have := (gapbounds i).2; omega)
    have small : gap i≤tag F i := (gapbounds i).2.trans (hN.trans (by have := tagbig i; omega))
    exact (b.property i hi).gcd_eq.trans ((Nat.coprime_self_sub_left small).mpr
      ((tag_cop fpos i).coprime_dvd_right gd).symm)
  have coFG : F.Coprime G := Nat.coprime_prod_right_iff.mpr fun i _ => (tag_cop fpos i).symm
  let a := Nat.chineseRemainder coFG 1 b.val
  change 0<F*G ∧ ∃ a : ℕ, a.Coprime (F*G) ∧ _
  refine ⟨Nat.mul_pos fpos (Finset.prod_pos fun i _ => tagpos i),a.val,
    Nat.coprime_mul_iff_right.mpr ⟨a.property.1.gcd_eq.trans (Nat.coprime_one_left _),
      a.property.2.gcd_eq.trans bcop⟩,?_⟩
  intro p hp hpc
  have base := (Nat.ModEq.of_dvd (dvd_mul_right F G) hpc).trans a.property.1
  have mark (i : ℕ) (hi : i<N) : tag F i∣p+gap i := by
    have dG : tag F i∣G := Finset.dvd_prod_of_mem (tag F) (mem_range.mpr hi)
    have e := (Nat.ModEq.of_dvd dG ((Nat.ModEq.of_dvd (dvd_mul_left G F) hpc).trans
      a.property.2)).trans (b.property i (mem_range.mpr hi))
    have sm : gap i≤tag F i := (gapbounds i).2.trans (hN.trans (by have := tagbig i; omega))
    have ed := e.add_right (gap i)
    rw [Nat.sub_add_cancel sm] at ed
    exact Nat.modEq_zero_iff_dvd.mp (ed.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  refine ⟨Nat.ModEq.of_dvd ((dvd_mul_left M 2).trans (dvd_mul_right (2*M) _)) base,?_⟩
  intro k j hk hj hk4 hkH
  let h := k*j-1
  have hh : 3≤h := by dsimp [h]; omega
  have hhH : h≤H := by dsimp [h]; omega
  have kb : k ≤ k*j := by simpa using Nat.mul_le_mul_left k (show 1≤j by omega)
  have dk := divides k (by omega) (by omega)
  have dh := divides h (by omega) (by omega)
  have rp : p%k=1 := by
    simpa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1<k)] using Nat.ModEq.of_dvd dk base
  have edge : k*(p/k+j)=p+h := by
    have := Nat.mod_add_div p k
    rw [Nat.mul_add]
    dsimp [h]
    omega
  have hsmall : h<p := by
    by_contra! hn
    have key := Nat.ModEq.of_dvd (divides p hp.pos (by omega)) base
    simp [Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt] at key
  have cH : (p:ZMod h)=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff p 1 h).mpr (Nat.ModEq.of_dvd dh base)
  let idx (s : ℕ) := s*(H+1)+(h-1)
  have idxb (s : ℕ) (hs : s<m) : idx s<N := by
    dsimp [idx,N]
    nlinarith [Nat.mul_le_mul_right (H+1) (show s+1≤m by omega),
      show h-1<H+1 by omega]
  have gapidx (s : ℕ) : gap (idx s)=h := by
    simp [gap,idx,Nat.add_mod,Nat.mod_eq_of_lt (by omega : h-1<H+1),Nat.sub_add_cancel (by omega : 1≤h)]
  have idxinj : Function.Injective idx := fun s t e => Nat.eq_of_mul_eq_mul_right (by omega : 0<H+1)
    (Nat.add_right_cancel e)
  have taginj : Function.Injective (tag F) := by
    intro i j e
    have same := congrArg (·+1) e
    simp only [tag_succ fpos] at same
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left fpos same)
  let S := (range m).image fun s => tag F (idx s)
  have size : S.card=m := (card_image_of_injective _ (taginj.comp idxinj)).trans (card_range m)
  rw [←size]
  apply PrimePositionMarkedRun.coprime_marked_run_counts S hp hk hh hsmall edge cH
  · intro u hu v hv ne
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    exact cop _ _ (idxb _ (mem_range.mp hs)) (idxb _ (mem_range.mp ht))
      (fun e => ne (congrArg (tag F) e))
  · intro u hu
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
    refine ⟨by have := tagbig (idx s); omega,?_,?_⟩
    · rw [tag_succ fpos]
      exact dh.trans (dvd_mul_right ..)
    · have dm := mark (idx s) (idxb _ (mem_range.mp hs))
      rw [gapidx,←edge] at dm
      exact ((tag_cop fpos _).coprime_dvd_right dk).dvd_of_dvd_mul_left dm

#print axioms explicit_modulus_run
#print axioms modulus_le_factorial
#print axioms modulus_le_power

/-- The logarithmic cost of the guaranteed residue class is quadratic in the
number of markers, uniformly over both window dimensions for each fixed M. -/
theorem log_modulus_quadratic (M : ℕ) (hM : 0<M) :
    ∃ C : ℝ, 0<C ∧ ∀ H m : ℕ,
      Real.log (modulus H m M) ≤ C * (((H+1)*(m+1) : ℕ) : ℝ)^2 := by
  obtain ⟨A,hA⟩ := vonMangoldt_cheby
  have upper (n : ℕ) : Real.log (PrimePositionWindowModulus.modulus n) ≤ |A| * n := by
    rw [PrimePositionWindowModulus.log_modulus]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self A) (Nat.cast_nonneg n))
    simpa [cumsum,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] using hA n
  let T : ℝ := |Real.log ((2*M : ℕ) : ℝ)| + 4 * |A| + 1
  have tpos : 0<T := by dsimp [T]; positivity
  refine ⟨2*T,by positivity,?_⟩
  intro H m
  let N := (H+1)*(m+1)
  let L := commonModulus (N+2)
  let F := 2*M*L
  have npos : 0<N := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have n1 : 1≤(N:ℝ) := by exact_mod_cast npos
  have lpos : 0<L := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ => Nat.succ_ne_zero i)
  have ldvd : L∣PrimePositionWindowModulus.modulus (N+3) := by
    apply Finset.lcm_dvd
    intro i hi
    exact PrimePositionWindowModulus.dvd_modulus (Nat.succ_pos _) (by have := mem_range.mp hi; omega)
  have logL : Real.log (L:ℝ) ≤ |A| * ((N:ℝ)+3) := by
    have le := Nat.le_of_dvd (PrimePositionWindowModulus.modulus_pos _) ldvd
    have leR : (L:ℝ) ≤ (PrimePositionWindowModulus.modulus (N+3):ℝ) := by exact_mod_cast le
    exact (Real.log_le_log (by exact_mod_cast lpos) leR).trans
      (by simpa using upper (N+3))
  have fpos : 0<F := by dsimp [F]; positivity
  have x0 : (0:ℝ)<((2*M:ℕ):ℝ) := by positivity
  have logF : Real.log (F:ℝ) ≤ |Real.log ((2*M:ℕ):ℝ)| + |A| * ((N:ℝ)+3) := by
    calc
      _ = Real.log ((2*M:ℕ):ℝ) + Real.log (L:ℝ) := by
        change Real.log (((2*M:ℕ)*L:ℕ):ℝ) = _
        rw [Nat.cast_mul,Real.log_mul x0.ne' (by exact_mod_cast lpos.ne')]
      _ ≤ _ := add_le_add (le_abs_self _) logL
  have power := modulus_le_power H m M
  change modulus H m M ≤ (F*(N+1))^(N+1) at power
  have dpos := (explicit_modulus_run H m M hM).1
  have lg := Real.log_le_log (by exact_mod_cast dpos : 0<(modulus H m M:ℝ))
    (by exact_mod_cast power : (modulus H m M:ℝ) ≤ ((F*(N+1))^(N+1):ℕ))
  simp only [Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Real.log_mul (by exact_mod_cast fpos.ne' : (F:ℝ)≠0) (by positivity : (N:ℝ)+1≠0)] at lg
  have logN := Real.log_le_sub_one_of_pos (by positivity : 0<(N:ℝ)+1)
  have factor : Real.log (F:ℝ)+Real.log ((N:ℝ)+1) ≤ T*N := by
    dsimp [T]
    nlinarith [mul_nonneg (abs_nonneg (Real.log ((2*M:ℕ):ℝ))) (sub_nonneg.mpr n1),
      mul_nonneg (abs_nonneg A) (sub_nonneg.mpr n1)]
  calc
    _ ≤ ((N:ℝ)+1)*(T*N) := lg.trans (mul_le_mul_of_nonneg_left factor (by positivity))
    _ ≤ (2*(N:ℝ))*(T*N) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by change _ = 2*T*(N:ℝ)^2; ring

#print axioms log_modulus_quadratic

end ErdosStraus.PrimePositionCompositeRun
