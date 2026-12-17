import ErdosStraus.ConstructionMultiplicity

namespace ErdosStraus

/-- The fixed list itself realizes the indicated Egyptian fraction. -/
def IsEgyptianList (k n t : ℕ) (ds : List ℕ) : Prop :=
  ds.length = t ∧ (∀ d ∈ ds, 0 < d) ∧ (k : ℚ)/n = unitSum ds

/-- At least `J` expansions, counted up to permutation of the denominators. -/
def HasDistinctExpansions (k n t J : ℕ) : Prop :=
  ∃ F : Fin J → List ℕ, (∀ i, IsEgyptianList k n t (F i)) ∧
    ∀ i j, (F i).Perm (F j) → i = j

private def constructionQuartet (p V r u : ℕ) : List ℕ :=
  [2*(p*V), 2*(p*V), u, r*u]

private theorem constructionQuartet_valid {p V r D a : ℕ}
    (hp : 0 < p) (hV : 0 < V) (hr : 0 < r) (hD : 0 < D) (ha : 0 < a)
    (h₁ : 5*V = 4*p+1) (h₂ : V = r*D) (h₃ : 4*a = r+1) :
    IsEgyptianList 5 p 4 (constructionQuartet p V r (a*D)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro d hd
    simp only [constructionQuartet, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> positivity
  · have h := construction_identity hp hV hr hD ha h₁ h₂ h₃
    have split := unit_split (p*V)
    push_cast at split
    simp only [constructionQuartet, unitSum_cons, unitSum_nil, add_zero, Nat.cast_mul,
      Nat.cast_ofNat]
    rw [h, split]
    ring

/-- After cancelling the two common entries, the remaining ordered pair is
`u,r*u`. Its smaller element and the ratio of the larger to it recover `r`. -/
private theorem constructionQuartet_recover {p V r s u v : ℕ}
    (hu : 0 < u) (hr : 0 < r) (hs : 0 < s)
    (h : (constructionQuartet p V r u).Perm (constructionQuartet p V s v)) : r = s := by
  have pair : [u,r*u].Perm [v,s*v] := h.cons_inv.cons_inv
  have left : u ≤ r*u := by simpa using Nat.mul_le_mul_right u hr
  have right : v ≤ s*v := by simpa using Nat.mul_le_mul_right v hs
  have uv : u ∈ [v,s*v] := pair.subset (by simp)
  have vu : v ∈ [u,r*u] := pair.symm.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at uv vu
  have : v = u := by omega
  subst v
  have last : r*u ∈ [s*u] := pair.cons_inv.subset (by simp)
  exact Nat.eq_of_mul_eq_mul_right hu (by simpa using last)

/-- Distinct eligible divisors of a fixed cofactor yield distinct denominator
multisets at each of the two requested lengths. No primality is required. -/
theorem distinct_expansions_of_construction_divisors {p V J : ℕ} (hp : 0 < p)
    (hV : 5*V = 4*p+1) (r : Fin J → ℕ) (hr : Function.Injective r)
    (hdiv : ∀ i, r i ∣ V ∧ r i % 4 = 3) :
    HasDistinctExpansions 5 p 4 J ∧ HasDistinctExpansions 6 p 5 J := by
  let a (i : Fin J) := (r i+1)/4
  let D (i : Fin J) := V/r i
  let u (i : Fin J) := a i*D i
  let F (i : Fin J) := constructionQuartet p V (r i) (u i)
  have hpos : 0 < V := by omega
  have hfactor (i : Fin J) : V = r i*D i := (Nat.mul_div_cancel' (hdiv i).1).symm
  have hrpos (i : Fin J) : 0 < r i := by have := (hdiv i).2; omega
  have hap (i : Fin J) : 0 < a i := by dsimp [a]; have := (hdiv i).2; omega
  have hdpos (i : Fin J) : 0 < D i := Nat.pos_of_mul_pos_left (hfactor i ▸ hpos)
  have hu (i : Fin J) : 0 < u i := Nat.mul_pos (hap i) (hdpos i)
  have hfour (i : Fin J) : IsEgyptianList 5 p 4 (F i) :=
    constructionQuartet_valid hp hpos (hrpos i) (hdpos i) (hap i) hV (hfactor i)
      (by dsimp [a]; have := (hdiv i).2; omega)
  have hinj (i j : Fin J) (h : (F i).Perm (F j)) : i = j :=
    hr (constructionQuartet_recover (hu i) (hrpos i) (hrpos j) h)
  refine ⟨⟨F,hfour,hinj⟩,⟨fun i => p :: F i,?_,fun i j h => hinj i j h.cons_inv⟩⟩
  intro i
  obtain ⟨hlen,hpositive,heq⟩ := hfour i
  refine ⟨by simp [hlen], ?_, ?_⟩
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hp
    · exact hpositive d hd
  · rw [unitSum_cons, ← heq, ← add_div]
    norm_num

/-- Every identity residue class contains arbitrarily large primes with at least
`J` different exact-length expansions for each numerator, even after quotienting
the denominator lists by permutation. -/
theorem exists_prime_many_distinct_expansions (H J N : ℕ) (hH : 0 < H) :
    ∃ p > N, p.Prime ∧ H ∣ p-1 ∧
      HasDistinctExpansions 5 p 4 J ∧ HasDistinctExpansions 6 p 5 J := by
  obtain ⟨p,hN,hp,hclass,hfive,r,hinj,hd⟩ := exists_prime_many_construction_divisors H J N hH
  exact ⟨p,hN,hp,hclass,
    distinct_expansions_of_construction_divisors hp.pos (V:=(4*p+1)/5) (by omega) r hinj hd⟩

#print axioms distinct_expansions_of_construction_divisors
#print axioms exists_prime_many_distinct_expansions

end ErdosStraus
