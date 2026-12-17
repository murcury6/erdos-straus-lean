import ErdosStraus.GeometricEndSpec
import ErdosStraus.GeometricSearch
import Mathlib.Data.List.Dedup

/-! Finite modular obstruction for a quintet on one geometric progression.
Only residues modulo 144 are used. Powers 16 and 4 agree modulo 144 for
every base, so each positive gap has a representative from 1 through 15. -/
namespace ErdosStraus.Geometric.SixMod

abbrev m := 144

private theorem periodic (a j : ℕ) : a^(j+16)%m = a^(j+4)%m := by
  have h : ∀ i : Fin m, i.val^16%m = i.val^4%m := by decide +kernel
  have h' : a^16%m = a^4%m := by
    simpa only [← Nat.pow_mod] using h ⟨a%m,Nat.mod_lt _ (by decide)⟩
  rw [pow_add, pow_add, Nat.mul_mod, h', ← Nat.mul_mod]

def jumps (a b : ℕ) : List (ℕ × ℕ) :=
  ((List.range 15).map fun i => (a^(i+1)%m,b^(i+1)%m)).dedup

private theorem jump_mem (a b g : ℕ) (hg : 0<g) :
    (a^g%m,b^g%m) ∈ jumps (a%m) (b%m) := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    by_cases h : g ≤ 15
    · simp only [jumps, List.mem_dedup, List.mem_map, List.mem_range]
      refine ⟨g-1,by omega,?_⟩
      rw [show g-1+1 = g by omega, ← Nat.pow_mod, ← Nat.pow_mod]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 16≤g)
      simpa only [Nat.add_comm 16 j, periodic] using ih (j+4) (by omega) (by omega)

structure State where
  num : ℕ
  ap : ℕ
  bp : ℕ
  deriving DecidableEq, Repr

def step (c : ℕ) (g : ℕ × ℕ) (z : State) : State :=
  ⟨(c*g.2*z.bp + g.1*z.num)%m, g.1*z.ap%m, g.2*z.bp%m⟩

def states (a b : ℕ) (c : ℕ) : List ℕ → List State
  | [] => [⟨c%m,1,1⟩]
  | d::ds => (jumps a b).flatMap fun g => (states a b d ds).map (step c g)

def sizes : Steps → List ℕ
  | [] => []
  | (_,v)::s => v.size :: sizes s

private theorem count_sizes (s : Steps) : (sizes s).sum = count s := by
  induction s with
  | nil => rfl
  | cons x s ih => rcases x with ⟨g,v⟩; simp [sizes,count,ih]

private theorem positive_sizes {s : Steps} (hs : valid s) : ∀ d ∈ sizes s, 0<d := by
  induction s with
  | nil => simp [sizes]
  | cons x s ih =>
    rcases x with ⟨g,v⟩
    simp only [sizes, List.forall_mem_cons]
    exact ⟨hs.2.1, ih hs.2.2⟩

private theorem weight_mod {p : ℕ} (hp : p%m=1) (u : Block) : u.weight p%m = u.size%m := by
  unfold Block.weight Block.size
  simp [Nat.add_mod, Nat.mul_mod, hp]

private theorem states_mem {p : ℕ} (hp : p%m=1) (a b : ℕ) (u : Block)
    (s : Steps) (hs : valid s) :
    ⟨polynomial p a b (u.weight p) s%m, a^(span s)%m, b^(span s)%m⟩ ∈
      states (a%m) (b%m) u.size (sizes s) := by
  induction s generalizing u with
  | nil => simp [polynomial,span,states,sizes,weight_mod hp]
  | cons x s ih =>
    rcases x with ⟨g,v⟩
    simp only [sizes,states,List.mem_flatMap,List.mem_map]
    refine ⟨_,jump_mem a b g hs.1,_,ih v hs.2.2,?_⟩
    unfold step
    simp only [polynomial,span,pow_add]
    congr 1 <;> simp [Nat.mul_mod, Nat.add_mod, weight_mod hp, mul_assoc]

/-- All ordered compositions of n into positive parts with bounded length. -/
def compositions : ℕ → ℕ → List (List ℕ)
  | 0,n => if n=0 then [[]] else []
  | fuel+1,n => if n=0 then [[]] else
      (List.range n).flatMap fun i => (compositions fuel (n-(i+1))).map ((i+1)::·)

private theorem comp_mem (cs : List ℕ) (fuel n : ℕ) (hf : cs.length ≤ fuel)
    (ht : cs.sum=n) (hp : ∀ c ∈ cs, 0<c) : cs ∈ compositions fuel n := by
  induction fuel generalizing n cs with
  | zero =>
    have he : cs=[] := List.length_eq_zero_iff.mp (by omega)
    subst cs; simp_all [compositions]
  | succ fuel ih =>
    cases cs with
    | nil => simp_all [compositions]
    | cons c cs =>
      have hc := hp c (by simp)
      simp only [List.sum_cons] at ht
      have hn : n ≠ 0 := by omega
      simp only [compositions,if_neg hn,List.mem_flatMap,List.mem_map,List.mem_range]
      refine ⟨c-1,by omega,cs,?_,by simp [show c-1+1=c by omega]⟩
      apply ih
      · simpa using hf
      · omega
      · exact fun d hd => hp d (by simp [hd])

private def ends (c a : ℕ) := decide (EndpointOK c a)
private def allowed (c : ℕ) := (List.range m).filter (ends c)

private theorem end_mod {c a : ℕ} (h : EndpointOK c a) : EndpointOK c (a%m) := by
  unfold EndpointOK at h ⊢
  split at h <;> simp_all [Nat.mod_mod_of_dvd _ (by decide : 2∣m),
    Nat.mod_mod_of_dvd _ (by decide : 3∣m), Nat.mod_mod_of_dvd _ (by decide : 4∣m),
    Nat.mod_mod_of_dvd _ (by decide : 8∣m), Nat.mod_mod_of_dvd _ (by decide : 9∣m),
    Nat.mod_mod_of_dvd _ (by decide : 24∣m), Nat.mod_mod_of_dvd _ (by decide : 48∣m)]

private theorem mem_allowed {a c : ℕ} (h : EndpointOK c a) : a%m ∈ allowed c := by
  simp [allowed, ends, end_mod h, Nat.mod_lt _ (by decide : 0<m)]

private def passes (s : State) : Bool := decide (Nat.gcd m (6*s.ap*s.bp) ∣ s.num)

/-- Joint residues need only be coprime at the primes dividing 144. -/
private def scan : List ℕ → Bool
  | [] => false
  | c::cs =>
    (allowed c).any fun a => (allowed (cs.getLastD c)).any fun b =>
      Nat.gcd (Nat.gcd a b) m == 1 && (states a b c cs).any passes

private theorem table : (compositions 5 5).any scan = false := by
  set_option maxHeartbeats 0 in decide +kernel

private theorem gcd_reduced (a b : ℕ) (h : a.Coprime b) :
    Nat.gcd (Nat.gcd (a%m) (b%m)) m = 1 := by
  let d := Nat.gcd (Nat.gcd (a%m) (b%m)) m
  have hm : d ∣ m := Nat.gcd_dvd_right _ _
  have hu : d ∣ a%m := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hv : d ∣ b%m := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have lift (x : ℕ) (hx : d ∣ x%m) : d ∣ x := by
    rw [← Nat.mod_add_div x m]
    exact dvd_add hx (dvd_mul_of_dvd_left hm _)
  exact Nat.dvd_one.mp (h ▸ Nat.dvd_gcd (lift a hu) (lift b hv))

private theorem passes_of_dvd (a b e P : ℕ) (h : 6*(a*b)^e ∣ P) :
    passes ⟨P%m,a^e%m,b^e%m⟩ = true := by
  let d := Nat.gcd m (6*(a^e%m)*(b^e%m))
  have hd : d ∣ m := Nat.gcd_dvd_left _ _
  have hbase : d ∣ 6*(a^e%m)*(b^e%m) := Nat.gcd_dvd_right _ _
  have hcong : Nat.ModEq d (6*(a^e%m)*(b^e%m)) (6*(a*b)^e) := by
    rw [mul_pow, ← Nat.mul_assoc]
    exact (((Nat.mod_modEq _ m).of_dvd hd).mul_left 6).mul ((Nat.mod_modEq _ m).of_dvd hd)
  have hdP := dvd_trans ((hcong.dvd_iff (dvd_refl d)).mp hbase) h
  exact decide_eq_true (Nat.dvd_mod_iff hd |>.mpr hdP)

theorem impossible {p a b : ℕ} (hp : p%m=1) (hc : a.Coprime b)
    (u : Block) (s : Steps) (hu : 0<u.size) (hs : valid s)
    (ht : u.size + count s = 5) (ha : EndpointOK u.size a)
    (hb : EndpointOK ((sizes s).getLastD u.size) b)
    (hd : 6*(a*b)^(span s) ∣ polynomial p a b (u.weight p) s) : False := by
  have hpos : ∀ d ∈ u.size :: sizes s, 0<d := by simpa using And.intro hu (positive_sizes hs)
  have hsum : (u.size :: sizes s).sum = 5 := by simpa [count_sizes] using ht
  have hlen : (u.size :: sizes s).length ≤ 5 := by
    have general (l : List ℕ) (h : ∀ x ∈ l, 0<x) : l.length ≤ l.sum := by
      induction l with
      | nil => simp
      | cons x l ih =>
        have hh := h x (by simp)
        have := ih (fun y hy => h y (by simp [hy]))
        simp only [List.length_cons,List.sum_cons]; omega
    exact hsum ▸ general _ hpos
  have H := comp_mem _ 5 5 hlen hsum hpos
  have hit : (compositions 5 5).any scan = true := by
    refine List.any_eq_true.mpr ⟨_,H,?_⟩
    simp only [scan,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
    exact ⟨_,mem_allowed ha,_,mem_allowed hb,gcd_reduced a b hc,_,
      states_mem hp a b u s hs,passes_of_dvd _ _ _ _ hd⟩
  simp [table] at hit

end ErdosStraus.Geometric.SixMod
