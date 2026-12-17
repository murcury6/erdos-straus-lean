import ErdosStraus.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace ErdosStraus

/-- A prime that splits the remainder after taking the first denominator
`d * (x^2 + 2)` for the fraction `k / (1 + k*d*x^2)`. -/
def QuadraticWitness (k d x q : ℕ) : Prop :=
  q.Prime ∧ (2 * (k*d) - 1) ∣ q + 1 ∧ q ∣ x^2 + 2

/-- The ratio of the last two denominators recovers the witness prime. -/
theorem quadratic_witness_expansion {k d x q : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hw : QuadraticWitness k d x q) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ q*y = z ∧
      (k : ℚ) / (1 + k*d*x^2 : ℕ) = unitSum [d*(x^2+2), y, z] := by
  obtain ⟨hq, ⟨h, hh⟩, ⟨t, ht⟩⟩ := hw
  let n := 1 + k*d*x^2
  let c := 2*(k*d)-1
  have hkd : 0 < k*d := by positivity
  have hc : c+1 = 2*(k*d) := by dsimp [c]; omega
  have hh' : q+1 = c*h := hh
  have hhpos : 0 < h := by by_contra! hz; simp [show h=0 by omega] at hh'
  have htpos : 0 < t := by by_contra! hz; simp [show t=0 by omega] at ht
  have hn : 0 < n := by dsimp [n]; positivity
  have hqpos := hq.pos
  have he : k*(d*(q*t)) = n+c := by
    rw [← ht]; dsimp [n]; nlinarith only [hc]
  refine ⟨h*n*(d*t), h*n*(d*(q*t)), by positivity, by positivity, by ring, ?_⟩
  change (k : ℚ) / n = _
  rw [ht]
  simp only [unitSum_cons, unitSum_nil, add_zero, Nat.cast_mul]
  have he' : (k:ℚ)*(d*(q*t)) = n+c := by exact_mod_cast he
  have hh'' : (q:ℚ)+1 = c*h := by exact_mod_cast hh'
  field_simp
  nlinarith only [congrArg (fun u : ℚ => u * h) he', hh'']

theorem egyptian_of_quadratic_witness {k d x q : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hw : QuadraticWitness k d x q) : Egyptian k (1+k*d*x^2) 3 := by
  obtain ⟨y,z,hy,hz,_,hs⟩ := quadratic_witness_expansion hk hd hw
  refine ⟨[d*(x^2+2),y,z],rfl,?_,hs⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨by positivity,hy,hz⟩

theorem coprime_congr_left {m a b : ℕ} (h : a ≡ b [MOD m])
    (hb : b.Coprime m) : a.Coprime m := by
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
  rw [Nat.ModEq] at h
  rw [h, ← Nat.gcd_rec]
  exact hb.symm

/-- For each eligible prime and each progression of parameters, one
residue of the progression index produces a witness. -/
theorem quadratic_witness_residue (k d A M q : ℕ) (hM : 0 < M) (hqM : M < q)
    (hq : q.Prime) (hq8 : q % 8 = 1) (hc : (2*(k*d)-1) ∣ q+1) :
    ∃ b : ℕ, ∀ j : ℕ, j % q = b % q → QuadraticWitness k d (A+M*j) q := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_neg_two_iff (p:=q) (by omega)).mpr (Or.inl hq8)
  have hm : (M : ZMod q) ≠ 0 := by
    intro h
    exact Nat.not_le_of_lt hqM (Nat.le_of_dvd hM ((ZMod.natCast_eq_zero_iff ..).mp h))
  let z := (r-(A:ZMod q))/(M:ZMod q)
  refine ⟨z.val,?_⟩
  intro j hj
  have hjz : (j:ZMod q) = z :=
    ((ZMod.natCast_eq_natCast_iff ..).mpr hj).trans (ZMod.natCast_zmod_val _)
  have hx : ((A+M*j:ℕ):ZMod q)=r := by push_cast; rw [hjz]; dsimp [z]; field_simp; ring
  refine ⟨hq,hc,(ZMod.natCast_eq_zero_iff ..).mp ?_⟩
  push_cast at hx ⊢
  rw [hx,pow_two,← hr]; ring

end ErdosStraus
