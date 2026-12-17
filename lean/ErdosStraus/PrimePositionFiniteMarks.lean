import ErdosStraus.PrimePositionCRTProduct

namespace ErdosStraus.PrimePositionFiniteMarks

open PrimePositionCRTProduct Finset

/-- The two positive valuations used at 3, and the single valuation used elsewhere. -/
def levels (q : ℕ) : Finset ℕ := if q = 3 then {2,7} else {2}

def modulusSupport : List ℕ → ℕ
  | [] => 1
  | q :: qs => modulusSupport qs * q

def avoids : List ℕ → ℕ → Prop
  | [], _ => True
  | q :: qs, p => avoids qs p ∧ ∀ e ∈ levels q, ¬Exact q e 11 p

def weight : List ℕ → ℚ
  | [] => 1
  | q :: qs => weight qs * (1 - ∑ e ∈ levels q, 1 / (q : ℚ)^e)

def admissible : List ℕ → Bool
  | [] => true
  | q :: qs => decide (q.Prime ∧ q.Coprime (modulusSupport qs) ∧ Nat.Coprime 11 q) &&
      admissible qs

theorem allowed_levels {q e : ℕ} (he : e ∈ levels q) : 0 < e ∧ 5 ∣ 2*e+1 := by
  by_cases hq : q = 3
  · simp [levels,hq] at he
    rcases he with rfl | rfl <;> decide
  · simp [levels,hq] at he
    subst e
    decide

/-- The shifted-prime density on every reduced progression outside a finite prime list. -/
theorem fiber_of_admissible (qs : List ℕ) (h : admissible qs = true) :
    Fiber (modulusSupport qs) (avoids qs) (weight qs : ℝ) := by
  induction qs with
  | nil => simpa [modulusSupport,avoids,weight] using unrestricted
  | cons q qs ih =>
    simp only [admissible, Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hp,hcop,hshift⟩,hs⟩ := h
    have H := avoid_exact (ih hs) hp hcop hshift (levels q) (fun e he => (allowed_levels he).1)
    simpa [weight,modulusSupport,avoids] using H

theorem has_mark {qs : List ℕ} {p : ℕ} (h : ¬avoids qs p) :
    ∃ q ∈ qs, ∃ e ∈ levels q, Exact q e 11 p := by
  classical
  induction qs with
  | nil => exact (h trivial).elim
  | cons q qs ih =>
    by_cases ht : avoids qs p
    · have hm : ¬∀ e ∈ levels q, ¬Exact q e 11 p := fun hh => h ⟨ht,hh⟩
      push_neg at hm
      exact ⟨q,List.mem_cons_self,hm⟩
    · obtain ⟨r,hr,e,he,hx⟩ := ih ht
      exact ⟨r,List.mem_cons_of_mem _ hr,e,he,hx⟩

/-- Nonidentity square residues modulo eleven supplying the certified finite witness. -/
def primes : List ℕ := [3,5,31,37,47,53,59,71,97,103,113,137,157,163]

theorem primes_admissible : admissible primes = true := by decide +kernel

theorem primes_coprime : Nat.Coprime 44 (modulusSupport primes) := by decide +kernel

theorem primes_eligible : ∀ q ∈ primes, q.Prime ∧ q.Coprime 4 ∧
    (q%11=3 ∨ q%11=4 ∨ q%11=5 ∨ q%11=9) := by decide +kernel

theorem weight_bound : (4/25 : ℚ) < 1/10 + 2/5*(1-weight primes) := by decide +kernel

#print axioms allowed_levels
#print axioms fiber_of_admissible
#print axioms has_mark
#print axioms primes_admissible
#print axioms primes_coprime
#print axioms primes_eligible
#print axioms weight_bound

end ErdosStraus.PrimePositionFiniteMarks
