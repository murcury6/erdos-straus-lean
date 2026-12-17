import ErdosStraus.QuadraticCompletionLaw
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.Polynomial.Basic

namespace ErdosStraus.QuadraticDensity

/-- A sufficient local hypothesis on the prescribed first denominator.
In each unit class modulo each divisor of c, a whole reduced progression
of primes has a root in the index, except below a fixed bound. -/
def LocalDivisors (c : ℕ) (T : ℕ → ℕ) : Prop :=
  ∀ s : ℕ, s ∣ c → ∀ u : ℕ, u.Coprime s →
    ∃ Q a B : ℕ, 0 < Q ∧ a < Q ∧ a.Coprime Q ∧ ∀ q : ℕ,
      q.Prime → q%Q=a → B < q →
        q ≡ u [MOD s] ∧ ∃ b : ℕ, ∀ j : ℕ, j%q=b%q → q ∣ T j

/-- This applies to any positive denominator sequence with a fixed positive
remainder numerator and locally soluble divisibility conditions on T. -/
theorem completion_asymptotic_of_local_divisors (k c : ℕ) (n T : ℕ → ℕ)
    (hc : 0 < c) (hn : ∀ j, 0 < n j) (hT : ∀ j, 0 < T j)
    (hsplit : ∀ j, k*T j = n j+c) (hlocal : LocalDivisors c T)
    {η : ℝ} (hη : 0 < η) : DensityOne (fun j =>
      let N := n j*T j
      let g := c.gcd N
      |2*(fixedFirstCount k (n j) (T j) : ℝ)*(c/g).totient /
        (((N/g)^2).divisors.card : ℝ)-1| ≤ η) := by
  let N (j : ℕ) := n j*T j
  let g (j : ℕ) := c.gcd (N j)
  have hN (j : ℕ) := Nat.mul_pos (hn j) (hT j)
  have hg (j : ℕ) : 0 < g j := Nat.gcd_pos_of_pos_left (N j) hc
  have hgc (j : ℕ) : g j ∣ c := Nat.gcd_dvd_left _ _
  have hgN (j : ℕ) : g j ∣ N j := Nat.gcd_dvd_right _ _
  have hV (j : ℕ) : 0 < N j / g j := Nat.div_pos (Nat.le_of_dvd (hN j) (hgN j)) (hg j)
  have hf : FrequentPrimeFactors c (fun j => N j/g j) := by
    intro s hs u L hu
    obtain ⟨Q,a,B,hQ,ha,hcop,hl⟩ := hlocal s hs u hu
    apply density_one_many_local_witnesses _ Q a (max B c) L hQ ha hcop
    intro q hq he hb
    obtain ⟨hr,b,hrb⟩ := hl q hq he ((le_max_left ..).trans_lt hb)
    refine ⟨b,fun j hj => ⟨hq,hr,?_⟩⟩
    have hd : q ∣ N j := dvd_mul_of_dvd_right (hrb j hj) _
    rw [← Nat.div_mul_cancel (hgN j)] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact h
    · exact (not_le_of_gt ((le_max_right ..).trans_lt hb)
        (Nat.le_of_dvd hc (h.trans (hgc j)))).elim
  apply (density_one_unordered_ratio_of_prime_factors c (fun j => N j/g j)
    (fun j => c/g j) hc hV (fun j => Nat.div_dvd_of_dvd (hgc j))
    (fun j => (Nat.coprime_div_gcd_div_gcd (hg j)).symm) hf hη).mono
  intro j hj
  have h₁ : ((c/g j:ℕ):ℚ)*g j = c := by exact_mod_cast Nat.div_mul_cancel (hgc j)
  have h₂ : ((N j/g j:ℕ):ℚ)*g j = N j := by exact_mod_cast Nat.div_mul_cancel (hgN j)
  have hn' : 0 < n j := hn j
  have ht' : 0 < T j := hT j
  have hv' := hV j
  have hN' : 0 < N j := hN j
  have reduced : ((c/g j:ℕ):ℚ)/(N j/g j:ℕ) = (c:ℚ)/N j := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [← h₁,← h₂]; ring
  have h := fixedFirstCount_eq (k:=k) (n:=n j) (T:=T j) (a:=c/g j) (m:=N j/g j) (by
    rw [reduced]; dsimp [N]; push_cast
    have ht : (k:ℚ)*T j=n j+c := by exact_mod_cast hsplit j
    field_simp; linarith)
  change |2*(fixedFirstCount k (n j) (T j):ℝ)*(c/g j).totient /
    (((N j/g j)^2).divisors.card:ℝ)-1| ≤ η
  rwa [h]

/-- An arithmetic progression of positive step attains every residue
modulo every prime exceeding the step, on a full class of indices. -/
theorem index_attains {q : ℕ} (hq : q.Prime) (A M : ℕ) (hM : 0 < M)
    (hMq : M < q) (r : ZMod q) :
    ∃ b : ℕ, ∀ j : ℕ, j%q=b%q → ((A+M*j:ℕ):ZMod q) = r := by
  letI : Fact q.Prime := ⟨hq⟩
  have hm : (M:ZMod q) ≠ 0 := by
    intro h
    exact (not_le_of_gt hMq) (Nat.le_of_dvd hM ((ZMod.natCast_eq_zero_iff ..).mp h))
  let z := (r-(A:ZMod q))/(M:ZMod q)
  refine ⟨z.val,fun j hj => ?_⟩
  have hjz : (j:ZMod q) = z :=
    ((ZMod.natCast_eq_natCast_iff ..).mpr hj).trans (ZMod.natCast_zmod_val _)
  push_cast; rw [hjz]; dsimp [z]; field_simp; ring

private theorem exists_power_neg_one (q e : ℕ) (hq : q.Prime) (he : 0 < e)
    (hclass : q ≡ 1 [MOD 2*e]) : ∃ z : ZMod q, z^e = -1 := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨w,hw⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hq)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hw
  have hdiv := (Nat.modEq_iff_dvd' hq.one_le).mp hclass.symm
  let z : ZMod q := (w : ZMod q) ^ (orderOf w / (2*e))
  have hz : orderOf z = 2*e := by
    dsimp [z]; rw [← orderOf_units (y:=w)]
    apply orderOf_pow_orderOf_div
    · rw [orderOf_units,hw]; have := hq.two_le; omega
    · rwa [orderOf_units,hw]
  refine ⟨z,IsPrimitiveRoot.eq_neg_one_of_two_right ?_⟩
  exact (IsPrimitiveRoot.iff_orderOf.mpr hz).pow (by positivity) (Nat.mul_comm 2 e)

private theorem local_divisors_crt (c E t B : ℕ) (T : ℕ → ℕ) (hc : 0 < c) (hE : 0 < E)
    (hcop : E.Coprime c) (ht : t.Coprime E) (hroot : ∀ q : ℕ, q.Prime →
      q ≡ t [MOD E] → B < q → ∃ b : ℕ, ∀ j : ℕ, j%q=b%q → q ∣ T j) :
    LocalDivisors c T := by
  intro s hs u hu
  have hsp : 0 < s := Nat.pos_of_dvd_of_pos hs hc
  have hco := Nat.Coprime.of_dvd_right hs hcop
  let r := Nat.chineseRemainder hco t u
  have hlt : r.val < E*s := Nat.chineseRemainder_lt_mul hco _ _ hE.ne' hsp.ne'
  refine ⟨E*s,r.val,B,by positivity,hlt,Nat.coprime_mul_iff_right.mpr
    ⟨coprime_congr_left r.property.1 ht,coprime_congr_left r.property.2 hu⟩,?_⟩
  intro q hq hclass hBq
  have hr : q ≡ r.val [MOD E*s] := hclass.trans (Nat.mod_eq_of_lt hlt).symm
  exact ⟨(hr.of_mul_left E).trans r.property.2,
    hroot q hq ((hr.of_mul_right s).trans r.property.1) hBq⟩

/-- The shift S^e has a root after negation modulo every prime that is one
modulo 2e. A second CRT condition independently prescribes the prime's
class modulo the remainder numerator. -/
theorem local_divisors_power (c e S d A M : ℕ) (hc : 0 < c) (he : 0 < e)
    (hM : 0 < M) (hcop : (2*e).Coprime c) :
    LocalDivisors c (fun j => d*((A+M*j)^e+S^e)) := by
  apply local_divisors_crt c (2*e) 1 M _ hc (by positivity) hcop (by simp)
  intro q hq hclass hMq
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨z,hz⟩ := exists_power_neg_one q e hq he hclass
  obtain ⟨b,hb⟩ := index_attains hq A M hM hMq ((S:ZMod q)*z)
  refine ⟨b,?_⟩
  intro j hj
  apply dvd_mul_of_dvd_right
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow,hb j hj,mul_pow,hz]; ring

/-- For every degree e, choose S with gcd(2e,kd S^e−1)=1.
The fixed first denominator d(x^e+S^e) then has the divisor-count
asymptotic, even along any prescribed progression of the parameter x. -/
theorem power_completion_asymptotic (k d e S A M : ℕ) (hd : 0 < d)
    (he : 0 < e) (hM : 0 < M) (hbig : 1 < k*d*S^e)
    (hcop : (2*e).Coprime (k*d*S^e-1)) {η : ℝ} (hη : 0 < η) :
    DensityOne (fun j =>
      let x := A+M*j
      let n := 1+k*d*x^e
      let T := d*(x^e+S^e)
      let c := k*d*S^e-1
      let N := n*T
      let g := c.gcd N
      |2*(fixedFirstCount k n T:ℝ)*(c/g).totient / (((N/g)^2).divisors.card:ℝ)-1| ≤ η) := by
  let c := k*d*S^e-1
  have hc : 0 < c := by dsimp [c]; omega
  have hs : 0 < S^e := Nat.pos_of_mul_pos_left (by omega : 0 < k*d*S^e)
  apply completion_asymptotic_of_local_divisors k c _ _ hc (fun j => by positivity)
    (fun j => by positivity) _ (local_divisors_power c e S d A M hc he hM hcop) hη
  intro j
  have hcc : c+1=k*d*S^e := by dsimp [c]; omega
  nlinarith only [hcc]

/-- S=2e always meets the preceding local conditions, without any
coprimality restriction on the degree, numerator, or leading coefficient. -/
theorem all_power_degrees_completion_asymptotic (k d e A M : ℕ)
    (hk : 0 < k) (hd : 0 < d) (he : 0 < e) (hM : 0 < M)
    {η : ℝ} (hη : 0 < η) :
    DensityOne (fun j =>
      let x := A+M*j
      let n := 1+k*d*x^e
      let T := d*(x^e+(2*e)^e)
      let c := k*d*(2*e)^e-1
      let N := n*T
      let g := c.gcd N
      |2*(fixedFirstCount k n T:ℝ)*(c/g).totient / (((N/g)^2).divisors.card:ℝ)-1| ≤ η) := by
  have hpow : 1 < (2*e)^e := one_lt_pow₀ (by omega) he.ne'
  have hbig : 1 < k*d*(2*e)^e :=
    hpow.trans_le (Nat.le_mul_of_pos_left _ (Nat.mul_pos hk hd))
  have hdiv : 2*e ∣ k*d*(2*e)^e := dvd_mul_of_dvd_right (dvd_pow_self _ he.ne') _
  exact power_completion_asymptotic k d e (2*e) A M hd he hM hbig
    (Nat.Coprime.of_dvd_left hdiv ((Nat.coprime_self_sub_right (by omega)).mpr (by simp))) hη

/-- A fixed linear divisor suffices on a progression, including moduli that
have common prime factors with its step. -/
theorem local_divisors_of_linear_factor (c A M : ℕ) (T : ℕ → ℕ)
    (hc : 0 < c) (hM : 0 < M) (hdiv : ∀ j, A+M*j ∣ T j) : LocalDivisors c T := by
  intro s hs u hu
  have hsp := Nat.pos_of_dvd_of_pos hs hc
  have heq : u%s ≡ u [MOD s] := Nat.mod_modEq _ _
  refine ⟨s,u%s,M,hsp,Nat.mod_lt _ hsp,coprime_congr_left heq hu,?_⟩
  intro q hq hclass hMq
  obtain ⟨b,hb⟩ := index_attains hq A M hM hMq 0
  exact ⟨hclass,b,fun j hj =>
    ((ZMod.natCast_eq_zero_iff ..).mp (hb j hj)).trans (hdiv j)⟩

/-- A polynomial F with natural coefficients taking a negative value -C
at an integer -S admits the same density law for 1+kd F(x), with the
prescribed first denominator d(F(x)+C). -/
theorem polynomial_completion_asymptotic (F : Polynomial ℕ) (k d S C A M : ℕ)
    (hd : 0 < d) (hM : 0 < M) (hbig : 1 < k*d*C)
    (hroot : (F.map (Nat.castRingHom ℤ)).eval (-(S:ℤ)) = -(C:ℤ))
    {η : ℝ} (hη : 0 < η) :
    DensityOne (fun j =>
      let x := A+M*j
      let n := 1+k*d*F.eval x
      let T := d*(F.eval x+C)
      let c := k*d*C-1
      let N := n*T
      let g := c.gcd N
      |2*(fixedFirstCount k n T:ℝ)*(c/g).totient / (((N/g)^2).divisors.card:ℝ)-1| ≤ η) := by
  let c := k*d*C-1
  have hc : 0 < c := by dsimp [c]; omega
  have hC : 0 < C := Nat.pos_of_mul_pos_left (by omega : 0 < k*d*C)
  have heval (x : ℕ) : (F.map (Nat.castRingHom ℤ)).eval (x:ℤ) = F.eval x :=
    (Polynomial.eval_map ..).trans (Polynomial.eval₂_at_apply ..)
  have hfac (x : ℕ) : x+S ∣ F.eval x+C := by
    have h := Polynomial.sub_dvd_eval_sub (x:ℤ) (-(S:ℤ)) (F.map (Nat.castRingHom ℤ))
    rw [heval,hroot,sub_neg_eq_add,sub_neg_eq_add] at h
    exact_mod_cast h
  apply completion_asymptotic_of_local_divisors k c _ _ hc (fun j => by positivity)
    (fun j => by positivity) _ _ hη
  · intro j
    have hcc : c+1=k*d*C := by dsimp [c]; omega
    nlinarith only [hcc]
  · apply local_divisors_of_linear_factor c (A+S) M _ hc hM
    intro j
    rw [show (A+S)+M*j=(A+M*j)+S by omega]
    exact dvd_mul_of_dvd_right (hfac _) _

private theorem odd_degree_negative_value (F : Polynomial ℕ) (hodd : Odd F.natDegree) :
    ∃ S C : ℕ, 1 < C ∧ (F.map (Nat.castRingHom ℤ)).eval (-(S:ℤ)) = -(C:ℤ) := by
  let G := F.map (Nat.castRingHom ℤ)
  let R := G.map (Int.castRingHom ℝ)
  have hdeg : R.natDegree = F.natDegree := by
    dsimp [R,G]
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Polynomial.natDegree_map_eq_of_injective Nat.cast_injective]
  have hl : R.leadingCoeff = (F.leadingCoeff:ℝ) := by
    dsimp [R,G]
    rw [Polynomial.leadingCoeff_map' Int.cast_injective,
      Polynomial.leadingCoeff_map' Nat.cast_injective]
    simp
  have hd : 0 < F.natDegree := by obtain ⟨b,hb⟩ := hodd; omega
  let P := R.comp (-Polynomial.X)
  have hp : 0 < P.degree := by
    apply Polynomial.natDegree_pos_iff_degree_pos.mp
    simpa [P,Polynomial.natDegree_comp,hdeg] using hd
  have hpneg : P.leadingCoeff ≤ 0 := by
    simp [P,Polynomial.comp_neg_X_leadingCoeff_eq,hdeg,hodd.neg_one_pow,hl]
  have ht := (P.tendsto_atBot_of_leadingCoeff_nonpos hp hpneg).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨S,hS⟩ := (ht.eventually (Filter.eventually_lt_atBot (-1:ℝ))).exists
  have hcast : P.eval (S:ℝ) = ((G.eval (-(S:ℤ)):ℤ):ℝ) := by
    change (R.comp (-Polynomial.X)).eval (S:ℝ) = _
    simp only [Polynomial.eval_comp,Polynomial.eval_neg,Polynomial.eval_X]
    simpa [R,Polynomial.eval_map] using
      (Polynomial.eval₂_at_apply (p:=G) (Int.castRingHom ℝ) (-(S:ℤ)))
  change P.eval (S:ℝ) < -1 at hS
  rw [hcast] at hS
  have hZ : G.eval (-(S:ℤ)) < -1 := by exact_mod_cast hS
  refine ⟨S,(-(G.eval (-(S:ℤ)))).toNat,by omega,?_⟩
  change G.eval (-(S:ℤ)) = _
  omega

/-- Every odd-degree polynomial with natural coefficients admits a single
shift C that works on every arithmetic progression of its parameter. -/
theorem odd_polynomial_completion_asymptotic (F : Polynomial ℕ) (k d : ℕ)
    (hk : 0 < k) (hd : 0 < d) (hodd : Odd F.natDegree) :
    ∃ C : ℕ, 1 < C ∧ ∀ A M : ℕ, 0 < M → ∀ η : ℝ, 0 < η →
      DensityOne (fun j =>
        let x := A+M*j
        let n := 1+k*d*F.eval x
        let T := d*(F.eval x+C)
        let c := k*d*C-1
        let N := n*T
        let g := c.gcd N
        |2*(fixedFirstCount k n T:ℝ)*(c/g).totient / (((N/g)^2).divisors.card:ℝ)-1| ≤ η) := by
  obtain ⟨S,C,hC,hroot⟩ := odd_degree_negative_value F hodd
  exact ⟨C,hC,fun A M hM η hη => polynomial_completion_asymptotic F k d S C A M hd hM
    (hC.trans_le (Nat.le_mul_of_pos_left _ (Nat.mul_pos hk hd))) hroot hη⟩

private theorem neg_two_dyadic_root (q a : ℕ) (hq : q.Prime) (h8 : q ≡ 3 [MOD 8]) :
    ∃ z : ZMod q, z^(2^a) = -2 := by
  letI : Fact q.Prime := ⟨hq⟩
  have hq8 : q%8=3 := h8
  have his : IsSquare (-2 : ZMod q) :=
    (ZMod.exists_sq_eq_neg_two_iff (p:=q) (by omega)).mpr (Or.inr hq8)
  suffices ∃ z : ZMod q, IsSquare z ∧ z^(2^a) = -2 by
    obtain ⟨z,_,hz⟩ := this
    exact ⟨z,hz⟩
  induction a with
  | zero => exact ⟨-2,his,by simp⟩
  | succ a ih =>
    obtain ⟨z,⟨v,hv⟩,hz⟩ := ih
    let b := v ^ ((q+1)/4)
    have heq : (b*b)^2 = z := by
      rw [hv,← pow_two,← pow_mul]
      dsimp [b]; rw [← pow_mul,show (q+1)/4*(2*2)=q+1 by omega,pow_succ,ZMod.pow_card]
    exact ⟨b*b,⟨b,rfl⟩,by rwa [pow_succ',pow_mul,heq]⟩

/-- Restricting x to arbitrarily high dyadic powers preserves the original
quadratic first denominator d(x²+2). This is a density statement in the
underlying arithmetic progression of roots, a zero-density subsequence of x. -/
theorem dyadic_original_shift_asymptotic (k d a A M : ℕ)
    (hk : 0 < k) (hd : 0 < d) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    DensityOne (fun j =>
      let x := (A+M*j)^(2^a)
      let n := 1+k*d*x^2
      let T := d*(x^2+2)
      let c := 2*k*d-1
      let N := n*T
      let g := c.gcd N
      |2*(fixedFirstCount k n T:ℝ)*(c/g).totient / (((N/g)^2).divisors.card:ℝ)-1| ≤ η) := by
  let c := 2*k*d-1
  have hkd := Nat.mul_pos hk hd
  have hcc : c+1=2*(k*d) := by dsimp [c]; rw [mul_assoc]; omega
  have hc : 0 < c := by omega
  have hodd : Odd c := ⟨k*d-1,by omega⟩
  apply completion_asymptotic_of_local_divisors k c _ _ hc (fun j => by positivity)
    (fun j => by positivity) _ _ hη
  · intro j; nlinarith only [hcc]
  · have hco : Nat.Coprime 8 c := (Nat.coprime_pow_left_iff (n:=3) (by decide) 2 c).mpr
      hodd.coprime_two_left
    apply local_divisors_crt c 8 3 M _ hc (by decide) hco (by decide)
    intro q hq hq8 hMq
    letI : Fact q.Prime := ⟨hq⟩
    obtain ⟨z,hz⟩ := neg_two_dyadic_root q (a+1) hq hq8
    obtain ⟨b,hb⟩ := index_attains hq A M hM hMq z
    refine ⟨b,fun j hj => dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff ..).mp ?_) _⟩
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at *
    rw [hb j hj,← pow_mul,← pow_succ,hz]; ring

#print axioms power_completion_asymptotic
#print axioms all_power_degrees_completion_asymptotic
#print axioms polynomial_completion_asymptotic
#print axioms odd_polynomial_completion_asymptotic
#print axioms dyadic_original_shift_asymptotic

end ErdosStraus.QuadraticDensity
