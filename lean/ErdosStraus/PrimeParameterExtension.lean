import ErdosStraus.PointwiseCoverage
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace ErdosStraus.PrimeQuadraticSieve

def NoFixedFirst (x : ℕ) : Prop :=
  ¬ ∃ ds : List ℕ, ds.length = 2 ∧ (∀ d ∈ ds, 0 < d) ∧
    (5 : ℚ)/(1+5*x^2 : ℕ) = unitSum ((x^2+2)::ds)

/-- Every prime value on this quadratic automatically lies in the progression
needed for the exact shift-nine criterion. -/
theorem prime_value_mod_90 {x : ℕ} (hp : (1+5*x^2).Prime) :
    (1+5*x^2)%90 = 1 := by
  have hx0 : 0 < x := by by_contra! h; simp [show x=0 by omega] at hp; exact Nat.not_prime_one hp
  have hx2 : 0 < x^2 := by positivity
  have h6 : ¬ 2 ∣ 1+5*x^2 ∧ ¬ 3 ∣ 1+5*x^2 := by
    constructor <;> intro h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
  have he : 1+5*x^2 ≡ 1+5*(x%6)^2 [MOD 6] :=
    ((Nat.mod_modEq x 6).symm.pow 2).mul_left 5 |>.add_left 1
  have hmod := Nat.mod_lt x (by decide : 0<6)
  have hx : x%6=0 := by
    change (1+5*x^2)%6 = (1+5*(x%6)^2)%6 at he
    interval_cases v : x%6 <;> norm_num [v] at he ⊢ <;> omega
  obtain ⟨w,hw⟩ := Nat.dvd_of_mod_eq_zero hx
  rw [hw, show 1+5*(6*w)^2=1+90*(2*w^2) by ring]
  simp

/-- The cofactor condition also applies to composite quadratic values in the
identity progression. This direction requires no primality hypothesis on n. -/
theorem no_fixed_first_factors_of_mod_90 {x : ℕ} (h90 : (1+5*x^2)%90=1) (hfail : NoFixedFirst x)
    {q : ℕ} (hq : q.Prime) (hodd : q ≠ 2) (hd : q ∣ x^2+2) : q%9=1 := by
  let p := 1+5*x^2
  have hdouble : 2*((p+9)/10) = x^2+2 := by dsimp [p]; omega
  have hq2 : ¬ q ∣ 2 := fun h => hodd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  rw [← hdouble] at hd
  by_contra hh
  apply hfail
  let U := (p+9)/10
  have hu : U%9=1 := by dsimp [U,p]; omega
  have hp9 : p%9=1 := by dsimp [p]; omega
  have hprod : (p*U)%9=1 := by rw [Nat.mul_mod,hp9,hu]
  obtain ⟨ds,hlen,hpos,hs⟩ := (nine_binary_iff_factor hprod).mpr
    ⟨q,hq,dvd_mul_of_dvd_right ((hq.dvd_mul.mp hd).resolve_left hq2) p,hh⟩
  refine ⟨ds,hlen,hpos,?_⟩
  rw [unitSum_cons,← hs]
  have hposp : 0 < p := by dsimp [p]; omega
  have hposu : 0 < U := by omega
  have he : 10*U=p+9 := by dsimp [p,U]; omega
  have he' : 10*(U:ℚ)=p+9 := by exact_mod_cast he
  change (5:ℚ)/p = _
  rw [← hdouble]; change (5:ℚ)/p=1/((2*U:ℕ):ℚ)+9/((2*(p*U):ℕ):ℚ)
  push_cast
  field_simp
  linarith only [he']

/-- Every odd prime factor of x²+2 is 1 modulo 9 at a prime value where
the prescribed first term fails. -/
theorem no_fixed_first_prime_factors {x : ℕ} (hp : (1+5*x^2).Prime) (hfail : NoFixedFirst x)
    {q : ℕ} (hq : q.Prime) (hodd : q ≠ 2) (hd : q ∣ x^2+2) : q%9=1 :=
  no_fixed_first_factors_of_mod_90 (prime_value_mod_90 hp) hfail hq hodd hd

private def roots (q : ℕ) [NeZero q] (a : ℤ) : Finset (ZMod q) :=
  Finset.univ.filter (fun z => z^2 = (a:ZMod q))

/-- We sieve the residue of 5x. Its square equals -5 at roots of
1+5x², or -50 at roots of x²+2. Multiplication by 5 permutes the
residues at all the primes used below. -/
def forbidden (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  roots q (-5) ∪ (if q%9=1 then ∅ else roots q (-50))

theorem avoids_forbidden {x q : ℕ} (hp : (1+5*x^2).Prime) (hfail : NoFixedFirst x)
    (hq : q.Prime) (hql : 5 < q) (hqp : q < 1+5*x^2) :
    letI : NeZero q := ⟨hq.ne_zero⟩
    (5*(x:ZMod q)) ∉ forbidden q := by
  letI : Fact q.Prime := ⟨hq⟩
  have h5 : (5:ZMod q) ≠ 0 := fun h => by
    have hd := (ZMod.natCast_eq_zero_iff 5 q).mp h
    exact (not_le_of_gt hql) (Nat.le_of_dvd (by decide) hd)
  intro h
  rcases Finset.mem_union.mp h with h | h
  · have hr := (Finset.mem_filter.mp h).2
    push_cast at hr
    have hz : (5:ZMod q) * (1+5*(x:ZMod q)^2) = 0 := by linear_combination hr
    have hdn : q ∣ 1+5*x^2 := (ZMod.natCast_eq_zero_iff ..).mp (by
      push_cast; exact (mul_eq_zero.mp hz).resolve_left h5)
    exact hqp.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdn)
  · split_ifs at h with hc
    · simp at h
    have hr := (Finset.mem_filter.mp h).2
    push_cast at hr
    have hz : (5:ZMod q)^2 * ((x:ZMod q)^2+2) = 0 := by linear_combination hr
    have hd : q ∣ x^2+2 := (ZMod.natCast_eq_zero_iff ..).mp (by
      push_cast; exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 h5))
    exact hc (no_fixed_first_prime_factors hp hfail hq (by omega) hd)

/-- The two quadratic splitting conditions are periodic with period 360. -/
def localWeight (u : ℕ) : ℕ :=
  (if (u%4=1) = (u%5=1 ∨ u%5=4) then 2 else 0) +
  (if u%9≠1 ∧ (u%8=1 ∨ u%8=3) then 2 else 0)

private theorem card_roots (q : ℕ) [Fact q.Prime] (h : q≠2) (a : ℤ) :
    ((roots q a).card : ℤ) = legendreSym q a+1 := by
  have hset : roots q a = {z : ZMod q | z^2=(a:ZMod q)}.toFinset := by
    ext z; simp [roots]
  rw [hset]; exact legendreSym.card_sqrts q h a

private theorem neg_five_roots (q : ℕ) [Fact q.Prime] (hq : 5<q) :
    (roots q (-5)).card = if (q%4=1) = (q%5=1 ∨ q%5=4) then 2 else 0 := by
  have hp : q.Prime := Fact.out
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have h5 : q%5≠0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hs := card_roots q (by omega) (-5)
  have hsym : legendreSym q (-5) = ZMod.χ₄ q * legendreSym 5 q := by
    rw [show (-5:ℤ)=(-1)*5 by norm_num,legendreSym.mul,legendreSym.at_neg_one (by omega)]
    exact congrArg _ (legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (q:=q) (by decide) (by omega))
  rw [hsym] at hs
  have htable : ∀ t : ZMod 5,
      ((Finset.univ.filter (fun y : ZMod 5 => y^2=t)).card : ℤ)=
        if t=0 then 1 else if t=1 ∨ t=4 then 2 else 0 := by decide
  have ht := (card_roots 5 (by decide) (q:ℤ)).symm.trans (by
    simpa [roots] using htable (q:ZMod 5))
  have hz : (q:ZMod 5) ≠ 0 := fun h => h5 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff ..).mp h))
  have he1 : (q:ZMod 5)=1 ↔ q%5=1 := ZMod.natCast_eq_natCast_iff q 1 5
  have he4 : (q:ZMod 5)=4 ↔ q%5=4 := ZMod.natCast_eq_natCast_iff q 4 5
  simp only [hz,if_false,he1,he4] at ht
  rcases (show q%4=1 ∨ q%4=3 by omega) with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h,one_mul] at hs
    by_cases hr : q%5=1 ∨ q%5=4 <;> simp [h,hr] at ht ⊢ <;>
      first | omega | exact Finset.card_eq_zero.mp (by omega)
  · rw [ZMod.χ₄_nat_three_mod_four h,neg_one_mul] at hs
    have hnot : q%4 ≠ 1 := by omega
    by_cases hr : q%5=1 ∨ q%5=4 <;> simp [hnot,hr] at ht ⊢ <;>
      first | omega | exact Finset.card_eq_zero.mp (by omega)

private theorem neg_fifty_roots (q : ℕ) [Fact q.Prime] (hq : 5<q) :
    (roots q (-50)).card = if q%8=1 ∨ q%8=3 then 2 else 0 := by
  have hs := card_roots q (by omega) (-50)
  have h5 : ((5:ℤ):ZMod q) ≠ 0 := by
    have hn : ((5:ℕ):ZMod q) ≠ 0 := fun h =>
      (Nat.not_dvd_of_pos_of_lt (by decide) hq) ((ZMod.natCast_eq_zero_iff ..).mp h)
    simpa using hn
  rw [show (-50:ℤ)=(-2)*5^2 by norm_num,legendreSym.mul,
    legendreSym.sq_one' q h5,mul_one,legendreSym.at_neg_two (by omega),
    ZMod.χ₈'_nat_eq_if_mod_eight] at hs
  have hp : q.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have h8 := Nat.mod_lt q (by decide : 0<8)
  interval_cases h : q%8 <;> simp_all <;> omega

theorem card_forbidden {q : ℕ} (hp : q.Prime) (hq : 5<q) :
    letI : NeZero q := ⟨hp.ne_zero⟩
    (forbidden q).card = localWeight q := by
  letI : Fact q.Prime := ⟨hp⟩
  have hd : Disjoint (roots q (-5)) (roots q (-50)) := by
    apply Finset.disjoint_left.mpr
    intro z hz ht
    have hj := (Finset.mem_filter.mp hz).2.symm.trans (Finset.mem_filter.mp ht).2
    have h45 : q ∣ 45 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast at hj ⊢; linear_combination hj)
    have := hp.dvd_mul.mp (show q ∣ 5*9 from h45)
    rcases this with h | h
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) hq) h
    · have := hp.dvd_of_dvd_pow (show q ∣ 3^2 from h)
      exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<q)) this
  by_cases h : q%9=1
  · simp [forbidden,h,localWeight,neg_five_roots q hq]
  · simp [forbidden,h,localWeight,Finset.card_union_of_disjoint hd,neg_five_roots q hq,
      neg_fifty_roots q hq]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- The mean number of excluded classes is 176/96 = 11/6. -/
theorem sieve_dimension_census :
    let U := (Finset.range 360).filter (fun r => r.Coprime 360)
    U.card = 96 ∧ ∑ r ∈ U, localWeight r = 176 := by decide

#print axioms avoids_forbidden
#print axioms card_forbidden
#print axioms sieve_dimension_census

end ErdosStraus.PrimeQuadraticSieve
