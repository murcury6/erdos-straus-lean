import ErdosStraus.PrimePositionSlowCounts

namespace ErdosStraus.PrimePositionFlatHeight

open Real PrimePositionFlatCells PrimePositionFlatTail PrimePositionFlatRate
open PrimePositionFlatPrimeLimit PrimePositionSlowCounts

/-- A feasible cell forces a lower bound on the logarithm of the endpoint,
using the full hyperbola n(n+1). -/
theorem endpoint_height {n i j x : ℕ} (hx : 0<x) (ok : cutoff n i≤j)
    (a : n+i≤x.factorization 7) (b : n+j≤x.factorization 13) :
    (n:ℝ)*(u+v)+2*s*sqrt ((n:ℝ)*(n+1))-(u+v)/2≤log (x:ℝ) := by
  have up : 0<u := log_pos (by norm_num)
  have vp : 0<v := log_pos (by norm_num)
  have sn : 0≤s := sqrt_nonneg _
  have ss : s^2=u*v := sq_sqrt (mul_pos up vp).le
  let X : ℝ := (i:ℝ)+1/2
  let Y : ℝ := (j:ℝ)+1/2
  let T : ℝ := (n:ℝ)*(n+1)
  have tn : 0≤T := by dsimp [T]; positivity
  have okr : 4*(n:ℝ)*(n+1)≤(2*(i:ℝ)+1)*(2*(j:ℝ)+1) := by
    exact_mod_cast (cutoff_le n i j).mp ok
  have xy : T≤X*Y := by dsimp [T,X,Y]; linarith only [okr]
  have mg : 2*s*sqrt T≤u*X+v*Y := by
    have ax : 0≤u*X := mul_nonneg up.le (by dsimp [X]; positivity)
    have by' : 0≤v*Y := mul_nonneg vp.le (by dsimp [Y]; positivity)
    apply (sq_le_sq₀ (by positivity) (add_nonneg ax by')).mp
    have ls : (2*s*sqrt T)^2=4*(u*v)*T := by rw [mul_pow,sq_sqrt tn,mul_pow,ss]; ring
    rw [ls]
    nlinarith only [sq_nonneg (u*X-v*Y),mul_le_mul_of_nonneg_left xy (mul_pos up vp).le]
  have cp := ((show Nat.Coprime 7 13 by decide).pow_left (n+i)).pow_right (n+j)
  have dv : 7^(n+i)*13^(n+j) ∣ x := cp.mul_dvd_of_dvd_of_dvd
    (((show Nat.Prime 7 by decide).pow_dvd_iff_le_factorization hx.ne').mpr a)
    (((show Nat.Prime 13 by decide).pow_dvd_iff_le_factorization hx.ne').mpr b)
  have le : (7:ℝ)^(n+i)*13^(n+j)≤x := by exact_mod_cast Nat.le_of_dvd hx dv
  have logs := log_le_log (by positivity) le
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at logs
  change ((n+i:ℕ):ℝ)*u+((n+j:ℕ):ℝ)*v≤log (x:ℝ) at logs
  push_cast at logs
  dsimp [X,Y,T] at mg
  linarith only [logs,mg]

/-- Pointwise height obstruction for an actual Type II count pair at gap three. -/
theorem slow_prime_height {n N p : ℕ} (hp : p.Prime) (big : 3<p) (en : 0<N) (hn : 0<n)
    (slow : slowII 0 N n p) :
    log (base N:ℝ)+(n:ℝ)*(u+v)+2*s*sqrt ((n:ℝ)*(n+1))-(u+v)/2≤log ((p:ℝ)+3) := by
  have screened := (gap_three_threshold N n p hp big en hn).mp
    ((gap_three_slow_count_iff hp big en hn).mp slow)
  have finish {i j x : ℕ} (e : base N*x=p+3) (ok : cutoff n i≤j)
      (a : n+i≤x.factorization 7) (b : n+j≤x.factorization 13) :
      log (base N:ℝ)+(n:ℝ)*(u+v)+2*s*sqrt ((n:ℝ)*(n+1))-(u+v)/2≤log ((p:ℝ)+3) := by
    have hx : 0<x := by
      by_contra! z
      have z' : x=0 := by omega
      simp [z'] at e
    have edges : (base N:ℝ)*x=(p:ℝ)+3 := by exact_mod_cast e
    rw [←edges,log_mul (by unfold base; positivity) (by positivity)]
    linarith only [endpoint_height hx ok a b]
  rcases screened with ⟨i,_,_,x,e,a,b⟩|⟨_,x,e,a,b⟩
  · change x.factorization 7=n+i at a
    exact finish e (le_refl _) a.ge b
  · change n+stop n≤x.factorization 7 at a
    have zero : cutoff n (stop n)≤0 := by rw [cutoff_le]; unfold stop; nlinarith
    exact finish e zero a (by simpa using b)

theorem slow_prime_rate_height {n N p : ℕ} (hp : p.Prime) (big : 3<p) (en : 0<N) (hn : 0<n)
    (slow : slowII 0 N n p) :
    log (base N:ℝ)+(n:ℝ)*rate-(u+v)/2≤log ((p:ℝ)+3) := by
  have rt : (n:ℝ)≤sqrt ((n:ℝ)*(n+1)) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    nlinarith only [Nat.cast_nonneg n (α:=ℝ)]
  have sn : 0≤s := sqrt_nonneg _
  unfold rate
  linarith only [slow_prime_height hp big en hn slow,mul_le_mul_of_nonneg_left rt sn]

#print axioms endpoint_height
#print axioms slow_prime_height
#print axioms slow_prime_rate_height
end ErdosStraus.PrimePositionFlatHeight
