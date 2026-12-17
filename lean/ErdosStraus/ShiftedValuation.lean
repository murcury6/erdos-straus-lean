import ErdosStraus.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

namespace ErdosStraus

/-- A localized triple with the first denominator divisible by the power b. -/
theorem shifted_local_triple {b N L h t : ℕ} (hb : 0<b) (hN : 0<N) (hh : 0<h) (ht : 0<t)
    (hL : 5*h=L+1) (hT : L*t=N+1) :
    (5:ℚ)/(b*N:ℕ) = 1/(b*h*t:ℕ) + 1/(b*N*h:ℕ) + 1/(b*N*h*t:ℕ) := by
  have hnum : 5*h*t=N+t+1 := by nlinarith [congrArg (fun z : ℕ => z*t) hL]
  have hr : 5*(h:ℚ)*t=N+t+1 := by exact_mod_cast hnum
  push_cast; field_simp; linarith only [hr]

/-- Transfer a positive triple at d to a quartet at n from n+c=A d
    when the designated first denominator x is divisible by c. -/
theorem shifted_transfer {n c A d x h t : ℕ} (hn : 0<n) (hc : 0<c) (hA : 0<A)
    (hd : 0<d) (hx : 0<x) (hh : 0<h) (ht : 0<t) (hs : n+c=A*d) (hdiv : c∣x)
    (he : (5:ℚ)/d=1/(x:ℚ)+1/(d*h:ℕ)+1/(d*h*t:ℕ)) : Egyptian 5 n 4 := by
  obtain ⟨y,rfl⟩ := hdiv
  have hy : 0<y := Nat.pos_of_mul_pos_left hx
  have hs' : (n:ℚ)+c=A*d := by exact_mod_cast hs
  have hD : (d:ℚ)=(n+c)/A := by field_simp; linarith
  refine ⟨[A*(c*y),n*A*y,n*h,n*h*t],rfl,?_,?_⟩
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> positivity
  · simp only [unitSum_cons,unitSum_nil,add_zero]
    push_cast at he ⊢
    calc
      (5:ℚ)/n = d/n * (5/d) := by field_simp
      _ = d/(n*(c*y)) + 1/(n*h) + 1/(n*h*t) := by rw [he]; field_simp
      _ = _ := by rw [hD]; field_simp; ring

private theorem prime_in_two_classes {m z : ℕ} (hm : 0<m) (hz : 0<z) (hcop : m.Coprime z)
    (a : ZMod m) (b : ZMod z) (ha : IsUnit a) (hb : IsUnit b) :
    ∃ L : ℕ, L>5 ∧ L.Prime ∧ (L:ZMod m)=a ∧ (L:ZMod z)=b := by
  letI : NeZero (m*z) := ⟨(Nat.mul_pos hm hz).ne'⟩
  let e := ZMod.chineseRemainder hcop
  have hU : IsUnit (e.symm (a,b)) := (Prod.isUnit_iff.mpr ⟨ha,hb⟩).map e.symm.toMonoidHom
  obtain ⟨L,hL,hpr,h⟩ := Nat.forall_exists_prime_gt_and_eq_mod hU 5
  have h' := congrArg e h
  rw [map_natCast, e.apply_symm_apply] at h'
  exact ⟨L,hL,hpr,congrArg Prod.fst h',congrArg Prod.snd h'⟩

/-- Choose a prime in the required progression for which r^E=-1 mod L. -/
private theorem shifted_auxiliary {r c : ℕ} (hr : r.Prime) (hr5 : r≠5) (hc : 0<c)
    (hcop : r.Coprime c) : ∃ L E : ℕ, 0<L ∧ 5*c∣L+1 ∧ L∣r^E+1 := by
  letI : Fact r.Prime := ⟨hr⟩
  have finish {L : ℕ} (hp : L.Prime) (hd : 5*c∣L+1) (hleg : @legendreSym L ⟨hp⟩ r = -1) :
      ∃ L E : ℕ, 0<L ∧ 5*c∣L+1 ∧ L∣r^E+1 := by
    letI : Fact L.Prime := ⟨hp⟩
    refine ⟨L,L/2,hp.pos,hd,(ZMod.natCast_eq_zero_iff ..).mp ?_⟩
    have he := legendreSym.eq_pow L (r:ℤ)
    rw [hleg] at he
    push_cast at he ⊢; linear_combination -he
  by_cases r2 : r=2
  · subst r
    have hc8 : (5*c).Coprime 8 := by
      have h := ((by decide : Nat.Coprime 5 2).mul_left hcop.symm).pow_right 3
      exact h
    obtain ⟨L,hL,hP,h5,h8⟩ := prime_in_two_classes (by positivity) (by decide) hc8 (-1) 3
      (by simp) ((ZMod.isUnit_iff_coprime 3 8).mpr (by decide))
    letI : Fact L.Prime := ⟨hP⟩
    have hd : 5*c∣L+1 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; rw [h5]; simp)
    have h8' : L%8=3 := (ZMod.natCast_eq_natCast_iff L 3 8).mp h8
    apply finish hP hd
    apply (legendreSym.eq_neg_one_iff' L).mpr
    rw [show ((2:ℕ):ZMod L) = 2 by norm_num,ZMod.exists_sq_eq_two_iff (by omega)]; omega
  · have h2 := (Nat.coprime_primes hr Nat.prime_two).mpr r2
    have h5 := (Nat.coprime_primes hr (by decide : Nat.Prime 5)).mpr hr5
    have hM : (4*(5*c)).Coprime r := ((h2.pow_right 2).mul_right (h5.mul_right hcop)).symm
    have odd := (hr.mod_two_eq_one_iff_ne_two).mpr r2
    obtain ⟨v,hv⟩ := quadraticChar_exists_neg_one' (F:=ZMod r) ((ZMod.ringChar_zmod_n r).substr r2)
    let b : ZMod r := if r%4=1 then v else 1
    have hb : IsUnit b := by dsimp [b]; split <;> simp
    obtain ⟨L,hL,hP,h5L,hbL⟩ := prime_in_two_classes (by positivity) hr.pos hM (-1) b (by simp) hb
    letI : Fact L.Prime := ⟨hP⟩
    have hDM : 4*(5*c)∣L+1 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; rw [h5L]; simp)
    have h4 : 4∣L+1 := (dvd_mul_right _ _).trans hDM
    have hD := (dvd_mul_left _ _).trans hDM
    apply finish hP hD
    by_cases h1 : r%4=1
    · rw [legendreSym.quadratic_reciprocity_one_mod_four h1 (by omega)]
      simpa [legendreSym,hbL,b,h1] using hv
    · have hr3 : r%4=3 := by omega
      rw [legendreSym.quadratic_reciprocity_three_mod_four hr3 (by omega)]
      simp [legendreSym,hbL,b,h1]

/-- For each fixed positive shift and each prime r different from five,
    a sufficiently high power of r dividing n+c settles both unit-fraction targets. -/
theorem shifted_prime_power {c r : ℕ} (hc : 0<c) (hr : r.Prime) (hr5 : r≠5) :
    ∃ e : ℕ, ∀ n : ℕ, 0<n → r^e∣n+c → Egyptian 5 n 4 ∧ Egyptian 6 n 5 := by
  let v := c.factorization r
  let C := c/r^v
  have hC : 0<C := Nat.ordCompl_pos r hc.ne'
  have hf : r^v*C=c := Nat.ordProj_mul_ordCompl_eq_self c r
  have hrc : r.Coprime C := Nat.coprime_ordCompl hr hc.ne'
  obtain ⟨L,E,hL,h5,hR⟩ := shifted_auxiliary hr hr5 hC hrc
  obtain ⟨b,hb⟩ := h5
  obtain ⟨t,ht⟩ := hR
  let h := C*b
  have hL' : 5*h=L+1 := by dsimp [h]; rw [hb]; ring
  have hh : 0<h := by omega
  have ht' : 0<t := by by_contra! hz; rw [show t=0 by omega,mul_zero] at ht; omega
  have hrV := pow_pos hr.pos v; have hrE := pow_pos hr.pos E
  refine ⟨v+E,?_⟩; intro n hn hd
  obtain ⟨A,hA⟩ := hd
  rw [pow_add] at hA
  have hA' : 0<A := by by_contra! hz; rw [show A=0 by omega,mul_zero] at hA; omega
  have hx : c∣r^v*h*t := ⟨b*t,by dsimp [h]; rw [←hf]; ring⟩
  have triple := shifted_local_triple hrV hrE hh ht' hL' ht.symm
  have H := shifted_transfer hn hc hA' (Nat.mul_pos hrV hrE) (by positivity : 0<r^v*h*t)
    hh ht' (hA.trans (Nat.mul_comm _ _)) hx triple
  exact ⟨H,five_to_six hn H⟩

/-- The factor five is itself sufficient at shift one. -/
theorem shifted_five_divisor {n : ℕ} (hn : 0<n) (hd : 5∣n+1) : Egyptian 5 n 4 ∧ Egyptian 6 n 5 := by
  obtain ⟨u,hu⟩ := hd
  have hu' : 0<u := by omega
  have he : Egyptian 5 n 2 := by
    refine ⟨[u,n*u],rfl,?_,?_⟩
    · intro d hd; simp only [List.mem_cons,List.not_mem_nil,or_false] at hd; rcases hd with rfl|rfl <;> positivity
    · simp only [unitSum_cons,unitSum_nil,add_zero,Nat.cast_mul,Nat.cast_ofNat]
      field_simp; exact_mod_cast (show 5*u=n+1 by omega)
  have H := egyptian_pad (by decide : 0<2) (by decide : 2≤4) he
  exact ⟨H,five_to_six hn H⟩

/-- Outside a finite initial range, smoothness of n+1 over any fixed finite
    set of primes gives both targets. The bound is a product of the prime-power thresholds. -/
theorem smooth_shift_targets (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime) :
    ∃ B : ℕ, ∀ n > B, (∀ r : ℕ, r.Prime → r∣n+1 → r∈S) →
      Egyptian 5 n 4 ∧ Egyptian 6 n 5 := by
  classical
  have bound (r : ℕ) (hr : r.Prime) : ∃ e : ℕ, ∀ n : ℕ,
      0<n → r^e∣n+1 → Egyptian 5 n 4 ∧ Egyptian 6 n 5 := by
    by_cases h : r=5
    · subst r; exact ⟨1,fun n hn hd => shifted_five_divisor hn (by simpa using hd)⟩
    · exact shifted_prime_power (c:=1) (by decide) hr h
  let E (r : ℕ) := if h : r.Prime then (bound r h).choose else 0
  have hE (r : ℕ) (hr : r.Prime) := (bound r hr).choose_spec
  refine ⟨∏ r ∈ S, r^(E r),?_⟩
  intro n hn hs
  by_contra hfail
  have hn0 : 0<n := by omega
  have hval (r : ℕ) (hr : r∈S) : (n+1).factorization r ≤ E r := by
    by_contra! h
    have hp := hS r hr
    have dvd := (hp.pow_dvd_iff_le_factorization (by omega : n+1≠0)).mpr h.le
    exact hfail (hE r hp n hn0 (by simpa [E,hp] using dvd))
  have sub : (n+1).factorization.support ⊆ S := by
    intro r hr
    change r ∈ (n+1).primeFactors at hr
    exact hs r (Nat.mem_primeFactors.mp hr).1 (Nat.mem_primeFactors.mp hr).2.1
  have prod : (∏ r ∈ S, r^((n+1).factorization r)) = n+1 := by
    calc
      _ = ∏ r ∈ (n+1).factorization.support, r^((n+1).factorization r) := by
        apply (Finset.prod_subset sub ?_).symm
        intro r _ hr
        simp [Finsupp.notMem_support_iff.mp hr]
      _ = n+1 := Nat.factorization_prod_pow_eq_self (by omega)
  have le := Finset.prod_le_prod' (s:=S) fun r hr =>
    Nat.pow_le_pow_right (hS r hr).pos (hval r hr)
  omega

#print axioms shifted_prime_power
#print axioms smooth_shift_targets

end ErdosStraus
