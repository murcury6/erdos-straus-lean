import ErdosStraus.ScaleThirteen
import ErdosStraus.ScaledDivisorCount

namespace ErdosStraus.GapSupportedScales

open Finset PrimePositionCounts ScaledDivisorCount

/-- When all prime factors of the scale divide the reduced gap, the set of
admissible divisors, and hence the strict one-divisible count, stays fixed. -/
theorem typeI_gap_supported {k p x h s a : ℕ} (hp : 0<p) (hx : 0<x)
    (hh : 0<h) (hsmall : h≤p) (hc : x.Coprime h) (shift : k*x=p+h)
    (hs : 0<s) (support : s∣h^a) :
    typeICount k (s*p) (s*x) = typeICount k p x := by
  have base := exact_scaled_typeI (s:=1) (by decide) hp hx hh hsmall hc shift
  simp only [one_mul] at base
  rw [exact_scaled_typeI hs hp hx hh hsmall hc shift,base]
  apply congrArg Finset.card
  ext e
  simp only [divisors,mem_filter,Nat.mem_divisors,mul_assoc]
  constructor
  · rintro ⟨⟨de,_⟩,large,res,free⟩
    have cop : e.Coprime h := by
      apply Nat.coprime_of_dvd
      intro q prime qe qh
      have qx := (Nat.dvd_add_iff_right qe).mpr (qh.trans res)
      exact (Nat.not_coprime_of_dvd_of_dvd prime.one_lt qx qh) hc
    exact ⟨⟨((cop.pow_right a).coprime_dvd_right support).dvd_of_dvd_mul_left de,by positivity⟩,
      large,res,free⟩
  · rintro ⟨⟨de,_⟩,rest⟩
    exact ⟨⟨de.trans (dvd_mul_left (p*x^2) s),by positivity⟩,rest⟩

/-- The first denominator 4·3ᵇ at 4/(13·3ᵇ) has exactly two strict
largest-only completions and exactly one strict both-divisible completion. -/
theorem thirteen_at_three_powers (b : ℕ) :
    typeICount 4 (13*3^b) (4*3^b)=2 ∧ typeIICount 4 (13*3^b) (4*3^b)=1 := by
  have pos : 0<(3:ℕ)^b := by positivity
  have keep := typeI_gap_supported (p:=13) (x:=4) (k:=4) (h:=3) (a:=b)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) pos dvd_rfl
  exact ⟨by simpa only [mul_comm 13 (3^b),mul_comm 4 (3^b)] using keep.trans ScaleThirteen.base_counts.1,
    ScaleThirteen.both_at_every_scale pos⟩

#print axioms typeI_gap_supported
#print axioms thirteen_at_three_powers

private theorem third_divisor {q : ℕ} (prime : q.Prime) (q3 : q≠3) :
    ∃ e∈divisors (q*13) 3 4, e≠26 ∧ e≠104 := by
  by_cases q2 : q=2
  · subst q
    exact ⟨32,by decide,by decide,by decide⟩
  by_cases q13 : q=13
  · subst q
    exact ⟨338,by decide,by decide,by decide⟩
  have not2 : ¬q∣2 := fun d => q2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)
  have not13 : ¬q∣13 := fun d => q13 ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp d)
  have not16 : ¬q∣16 := fun d => not2 (prime.dvd_of_dvd_pow (show q∣2^4 from d))
  have not26 : ¬q∣26 := by
    intro d
    exact (prime.dvd_mul.mp (show q∣2*13 from d)).elim not2 not13
  have not104 : ¬q∣104 := by
    intro d
    exact (prime.dvd_mul.mp (show q∣2^3*13 from d)).elim
      (fun h => not2 (prime.dvd_of_dvd_pow h)) not13
  have big : 4<q := by
    by_contra! small
    interval_cases q <;> norm_num at *
  have qp := prime.pos
  have test (e : ℕ) (qe : q∣e) (xe : 4<e) (dv : e∣q*13*4^2) (res : 3∣e+4) :
      ∃ e∈divisors (q*13) 3 4, e≠26 ∧ e≠104 := by
    refine ⟨e,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv,by positivity⟩,xe,res,
      fun d => not16 (qe.trans d)⟩,fun eq => not26 (eq ▸ qe),fun eq => not104 (eq ▸ qe)⟩
  have modnz : q%3≠0 := fun z => q3 (((Nat.prime_dvd_prime_iff_eq (by decide) prime).mp
    (Nat.dvd_of_mod_eq_zero z)).symm)
  by_cases qr : q%3=2
  · exact test q dvd_rfl big ⟨208,by ring⟩ (by omega)
  · exact test (2*q) (dvd_mul_left ..) (by omega) ⟨104,by ring⟩ (by omega)

/-- The smallest-denominator exact doubling at 4/13 survives scaling exactly
on powers of three. Every other positive scale produces a third Type I pair. -/
theorem thirteen_two_iff_three_power {s : ℕ} (hs : 0<s) :
    typeICount 4 (13*s) (4*s)=2 ↔ ∃ b : ℕ, s=3^b := by
  constructor
  · intro count
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd hs.ne' ?_⟩
    intro q prime qs
    by_contra q3
    let D := divisors (s*13) 3 4
    obtain ⟨e,he,ne26,ne104⟩ := third_divisor prime q3
    have es : e∈D := by
      obtain ⟨d,rest⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors d).trans
        (mul_dvd_mul (mul_dvd_mul qs dvd_rfl) dvd_rfl),by positivity⟩,rest⟩
    have d26 : 26∈D := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨8*s,by ring⟩,by positivity⟩,
      by decide,by decide,by decide⟩
    have d104 : 104∈D := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨2*s,by ring⟩,by positivity⟩,
      by decide,by decide,by decide⟩
    have sub : ({26,104,e}:Finset ℕ) ⊆ D := by simp [insert_subset_iff,d26,d104,es]
    have sz : ({26,104,e}:Finset ℕ).card=3 := by simp [Ne.symm ne26,Ne.symm ne104]
    have bound := card_le_card sub
    rw [sz] at bound
    have form := exact_scaled_typeI (s:=s) (p:=13) (x:=4) (k:=4) (h:=3)
      hs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change typeICount 4 (s*13) (s*4)=D.card at form
    rw [mul_comm s 13,mul_comm s 4,count] at form
    omega
  · rintro ⟨b,rfl⟩
    exact (thirteen_at_three_powers b).1

#print axioms thirteen_two_iff_three_power

end ErdosStraus.GapSupportedScales
