import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

namespace ErdosStraus.LucasCertificate

/-- Binary modular exponentiation with bounded recursion and an integer
    accumulator. Each squaring and multiplication is reduced modulo M. -/
def modPower (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, r => r%M
  | fuel+1, n, a, r =>
    if n=0 then r%M else
      modPower M fuel (n/2) ((a*a)%M) (if n%2=0 then r else (r*a)%M)

private theorem modPower_spec (M fuel n a r : ℕ) (h : n<2^fuel) :
    (modPower M fuel n a r : ZMod M) = (r:ZMod M)*a^n := by
  induction fuel generalizing n a r with
  | zero =>
    simp only [pow_zero] at h
    simp [modPower,show n=0 by omega,ZMod.natCast_mod]
  | succ fuel ih =>
    by_cases hn : n=0
    · simp [modPower,hn,ZMod.natCast_mod]
    have hhalf : n/2 < 2^fuel := by rw [pow_succ] at h; omega
    rw [modPower,if_neg hn,ih _ _ _ hhalf,ZMod.natCast_mod,Nat.cast_mul]
    by_cases he : n%2=0
    · rw [if_pos he,← sq,← pow_mul,show 2*(n/2)=n by omega]
    · rw [if_neg he,ZMod.natCast_mod,Nat.cast_mul,← sq,← pow_mul]
      nth_rw 2 [show n=2*(n/2)+1 by omega]
      rw [pow_succ]; ring

private theorem factor_mem {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hp : ∀ x∈fs, Nat.Prime x) (hd : q∣fs.prod) : q∈fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    rcases hq.dvd_mul.mp hd with h|h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hp x List.mem_cons_self)).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun y hy => hp y (List.mem_cons_of_mem _ hy)) h)

/-- A complete factorization of N-1 and a full-order witness certify
    primality, by mathlib's Lucas primality test. -/
theorem sound {N a fuel : ℕ} (fs : List ℕ) (hn : 1<N) (hb : N-1<2^fuel)
    (hf : fs.prod=N-1) (hpr : ∀ q∈fs, q.Prime)
    (hpow : modPower N fuel (N-1) a 1=1)
    (hrow : (fs.all fun q => (modPower N fuel ((N-1)/q) a 1)%N != 1)=true) : N.Prime := by
  apply lucas_primality N (a:ZMod N)
  · have h := modPower_spec N fuel (N-1) a 1 hb
    simpa [hpow] using h.symm
  · intro q hq hd hEq
    have hmem := factor_mem hq fs hpr (hf ▸ hd)
    have he := List.all_eq_true.mp hrow q hmem
    simp only [bne_iff_ne] at he
    apply he
    rw [← ZMod.val_natCast,modPower_spec N fuel _ a 1 ((Nat.div_le_self _ _).trans_lt hb),Nat.cast_one,
      one_mul,hEq,← Nat.cast_one,ZMod.val_natCast,Nat.mod_eq_of_lt hn]

end ErdosStraus.LucasCertificate
