import ErdosStraus.GeometricExpansion

namespace ErdosStraus

/-- A decomposition with a specified occurrence; other entries may repeat it. -/
def MarkedEgyptian (k n t m : ℕ) : Prop :=
  ∃ ds : List ℕ, ds.length=t ∧ (∀ d ∈ ds, 0<d) ∧ (k:ℚ)/n=unitSum ds ∧ m∈ds

private theorem marked_remainder {k n m : ℕ} {ds : List ℕ} (hm : m∈ds)
    (he : (k:ℚ)/n=unitSum ds) : unitSum (ds.erase m) = (k:ℚ)/n - 1/(m:ℚ) := by
  have h := he.trans (Geometric.unitSum_perm (List.perm_cons_erase hm))
  rw [unitSum_cons] at h; linarith

/-- Keep one occurrence of the mark at A = d+1; multiply every other
    denominator by p. The theorem identifies the output list itself. -/
theorem marked_left_list {L d p : ℕ} (hL : 0<L) (hd : 0<d)
    (hp : p=5*L*d+1) (ds : List ℕ) (hpos : ∀ v ∈ ds, 0<v)
    (he : (5:ℚ)/(d+1:ℕ)=unitSum ds) (hm : L*(d+1)∈ds) :
    let out := L*(d+1) :: (ds.erase (L*(d+1))).map (p*·)
    out.length=ds.length ∧ (∀ v∈out, 0<v) ∧ (5:ℚ)/p=unitSum out := by
  have hp' : 0<p := by omega
  have hrem := marked_remainder (k:=5) hm he
  dsimp only
  refine ⟨by simpa using (List.perm_cons_erase hm).length_eq.symm,?_,?_⟩
  · intro v hv; rcases List.mem_cons.mp hv with rfl|hv
    · positivity
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact Nat.mul_pos hp' (hpos w (List.mem_of_mem_erase hw))
  · rw [unitSum_cons,unitSum_scale,hrem,hp]
    push_cast; field_simp; ring

/-- At B=p-d, multiply precisely one occurrence of the specified mark by
    p, keeping all remaining entries at their original values. -/
theorem marked_right_list {L d p B : ℕ} (hL : 0<L) (hB : 0<B)
    (hp : p=5*L*d+1) (hBd : B+d=p) (ds : List ℕ) (hpos : ∀ v∈ds, 0<v)
    (he : (5:ℚ)/B=unitSum ds) (hm : L*B∈ds) :
    let out := (p*(L*B)) :: ds.erase (L*B)
    out.length=ds.length ∧ (∀ v∈out, 0<v) ∧ (5:ℚ)/p=unitSum out := by
  have hp' : 0<p := by omega
  have hrem := marked_remainder (k:=5) hm he
  dsimp only
  refine ⟨by simpa using (List.perm_cons_erase hm).length_eq.symm,?_,?_⟩
  · intro v hv; rcases List.mem_cons.mp hv with rfl|hv
    · positivity
    · exact hpos v (List.mem_of_mem_erase hv)
  · rw [unitSum_cons,hrem]; push_cast; field_simp
    have eq1 : (p:ℚ)=5*L*d+1 := by exact_mod_cast hp
    have eq2 : (B:ℚ)+d=p := by exact_mod_cast hBd
    nlinarith [congrArg (fun w : ℚ => 5*(L:ℚ)*w) eq2]

/-- For a divisor d of k, either of the two prescribed marks at the
    smaller arguments transfers to 5/(5k+1) without changing the length. -/
theorem marked_divisor_transfer {k d t : ℕ} (hk : 0<k) (hd : d ∣ k) :
    let p := 5*k+1
    let L := k/d
    let A := d+1
    let B := p-d
    1<A ∧ A<p ∧ 1<B ∧ B<p ∧
    (MarkedEgyptian 5 A t (L*A) ∨ MarkedEgyptian 5 B t (L*B) → Egyptian 5 p t) := by
  dsimp only
  have hdp := Nat.pos_of_dvd_of_pos hd hk
  have dle := Nat.le_of_dvd hk hd
  have hL := Nat.div_pos dle hdp
  have hm := Nat.div_mul_cancel hd
  have hEq : 5*k+1=5*(k/d)*d+1 := by rw [Nat.mul_assoc,hm]
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  rintro (⟨ds,hlen,hpos,he,hmark⟩|⟨ds,hlen,hpos,he,hmark⟩)
  · obtain ⟨hc,hp,hs⟩ := marked_left_list hL hdp hEq ds hpos he hmark
    exact ⟨_,hc.trans hlen,hp,hs⟩
  · obtain ⟨hc,hp,hs⟩ := marked_right_list hL (by omega : 0<5*k+1-d) hEq (by omega) ds hpos he hmark
    exact ⟨_,hc.trans hlen,hp,hs⟩

/-- A mark on a list of at least two entries yields a strictly larger
    marked denominator problem, permitting indefinite iteration. -/
theorem marked_successor {n L t : ℕ} (hn : 1<n) (hL : 0<L) (ht : 2≤t)
    (h : MarkedEgyptian 5 n t (L*n)) :
    ∃ p>n, ∃ T>0, MarkedEgyptian 5 p t (T*p) := by
  obtain ⟨ds,hlen,hpos,he,hmark⟩ := h
  let d := n-1
  have hd : 0<d := by dsimp [d]; omega
  have hdn : d+1=n := by dsimp [d]; omega
  let p := 5*L*d+1
  have hgt : n<p := by dsimp [p]; nlinarith [Nat.mul_le_mul_right d hL]
  have hmark' : L*(d+1)∈ds := hdn ▸ hmark
  have hs := marked_left_list (p:=p) hL hd rfl ds hpos (by simpa [hdn] using he) hmark'
  rw [hdn] at hs
  have hlen' := (List.perm_cons_erase hmark).length_eq
  have hne : ds.erase (L*n) ≠ [] := by intro hz; rw [hz] at hlen'; simp at hlen'; omega
  obtain ⟨T,hT⟩ := List.exists_mem_of_ne_nil _ hne
  refine ⟨p,hgt,T,hpos T (List.mem_of_mem_erase hT),_,hs.1.trans hlen,hs.2.1,hs.2.2,?_⟩
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨T,hT,Nat.mul_comm _ _⟩)

/-- At a least exception, solutions of both smaller problems exist, but the
    prescribed occurrence is impossible for every positive divisor d of k. -/
theorem least_failure_has_no_marks {k d t : ℕ} (hk : 0<k) (hd : d∣k)
    (hf : ¬Egyptian 5 (5*k+1) t)
    (least : ∀ n : ℕ, 2≤n → n<5*k+1 → Egyptian 5 n t) :
    let A := d+1
    let B := 5*k+1-d
    let L := k/d
    Egyptian 5 A t ∧ Egyptian 5 B t ∧ ¬MarkedEgyptian 5 A t (L*A) ∧ ¬MarkedEgyptian 5 B t (L*B) := by
  obtain ⟨hA,hAp,hB,hBp,transfer⟩ := marked_divisor_transfer (t:=t) hk hd
  exact ⟨least _ hA hAp,least _ hB hBp,(fun h => hf (transfer (Or.inl h))),
    (fun h => hf (transfer (Or.inr h)))⟩

/-- Iterate the left transfer along a strictly increasing sequence of
    solutions, with a compatible mark at every stage. -/
theorem marked_increasing_chain {n L t : ℕ} (hn : 1<n) (hL : 0<L) (ht : 2≤t)
    (h : MarkedEgyptian 5 n t (L*n)) :
    ∃ f : ℕ → ℕ, f 0=n ∧ StrictMono f ∧ ∀ j, ∃ T>0, MarkedEgyptian 5 (f j) t (T*f j) := by
  classical
  let State := {p : ℕ // 1<p ∧ ∃ T>0, MarkedEgyptian 5 p t (T*p)}
  have step (s : State) : ∃ r : State, s.val<r.val := by
    obtain ⟨T,hT,hs⟩ := s.property.2
    obtain ⟨r,hr,R,hR,he⟩ := marked_successor s.property.1 hT ht hs
    exact ⟨⟨r,lt_trans s.property.1 hr,R,hR,he⟩,hr⟩
  let start : State := ⟨n,hn,L,hL,h⟩
  let states := Nat.rec (motive:=fun _ => State) start (fun _ st => (step st).choose)
  refine ⟨fun j => (states j).val,rfl,strictMono_nat_of_lt_succ ?_,fun j => (states j).property.2⟩
  exact fun j => (step (states j)).choose_spec
end ErdosStraus

