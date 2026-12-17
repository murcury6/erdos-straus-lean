import ErdosStraus.Basic

namespace ErdosStraus

/-- Successive vertices of an integer path. The list records its unit denominators. -/
inductive DivisorPath (K : ℕ) : ℕ → ℕ → List ℕ → Prop where
  | stop (a : ℕ) : DivisorPath K a a []
  | edge {a b n : ℕ} {ds : List ℕ} (ha : 0<a) (hab : a<b)
      (hd : (b-a) ∣ K*a*b) (tail : DivisorPath K b n ds) :
      DivisorPath K a n ((K*a*b/(b-a)) :: ds)

theorem DivisorPath.telescope {K a n : ℕ} {ds : List ℕ} (hK : 0<K) (ha : 0<a)
    (h : DivisorPath K a n ds) :
    (∀ d ∈ ds, 0<d) ∧ unitSum ds = (1/(a:ℚ)-1/(n:ℚ))/K := by
  induction h with
  | stop x => simp
  | @edge a b n ds ha' hab hd tail ih =>
    have hb : 0<b := by omega
    obtain ⟨hpos,heq⟩ := ih hb
    let d := K*a*b/(b-a)
    have hp : d*(b-a)=K*a*b := Nat.div_mul_cancel hd
    have hdpos : 0<d := Nat.div_pos (Nat.le_of_dvd (by positivity) hd) (by omega)
    have diff : ((b-a : ℕ) : ℚ) = (b:ℚ)-a := Nat.cast_sub (by omega)
    have H : (d:ℚ)*((b:ℚ)-a) = K*a*(b:ℚ) := by
      rw [← diff]; exact_mod_cast hp
    refine ⟨by simpa [d] using And.intro hdpos hpos, ?_⟩
    change 1/(d:ℚ)+unitSum ds=_
    have hedge : 1/(d:ℚ) = (1/(a:ℚ)-1/(b:ℚ))/K := by
      field_simp
      linarith only [H]
    rw [hedge,heq, ← add_div]
    ring

theorem egyptian_of_divisorPath {k K n : ℕ} {ds : List ℕ} (hK : 0<K)
    (he : n=k*K+1) (h : DivisorPath K 1 n ds) : Egyptian k n ds.length := by
  obtain ⟨hp,hs⟩ := h.telescope hK (by decide)
  have hn : 0<n := by omega
  have hQ : (n:ℚ)=k*(K:ℚ)+1 := by exact_mod_cast he
  refine ⟨ds,rfl,hp,?_⟩
  rw [hs]
  norm_num
  field_simp
  linarith only [hQ]

theorem edge_dvd_left_square (K b f : ℕ) :
    f ∣ K*b*(b+f) ↔ f ∣ K*b^2 := by
  rw [show K*b*(b+f) = K*b^2 + f*(K*b) by ring]
  exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).symm

theorem edge_dvd_right_square (K b f : ℕ) :
    f ∣ K*b*(b+f) ↔ f ∣ K*(b+f)^2 := by
  rw [show K*(b+f)^2 = K*b*(b+f)+f*(K*(b+f)) by ring]
  exact Nat.dvd_add_iff_left (dvd_mul_right _ _)

/-- The four positive successive gaps satisfy the divisibility at each edge. -/
def FourEdges (K p d s t e : ℕ) : Prop :=
  0<d ∧ 0<s ∧ 0<t ∧ 0<e ∧ 1+d+s+t+e=p ∧
  d ∣ K*1*(1+d) ∧ s ∣ K*(1+d)*(1+d+s) ∧
  t ∣ K*(1+d+s)*(1+d+s+t) ∧ e ∣ K*(1+d+s+t)*p

/-- At a prime endpoint the two end gaps divide K. Each middle gap is
tested using the square at its nearer outer vertex. -/
theorem fourEdges_iff {K p d s t e : ℕ} (hp : p.Prime) :
    FourEdges K p d s t e ↔
      0<d ∧ 0<s ∧ 0<t ∧ 0<e ∧ 1+d+s+t+e=p ∧
      d ∣ K ∧ s ∣ K*(1+d)^2 ∧ t ∣ K*(p-e)^2 ∧ e ∣ K := by
  constructor
  · rintro ⟨hd,hs,ht,he,hn,h₁,h₂,h₃,h₄⟩
    have hecop : e.Coprime p := hp.coprime_iff_not_dvd.mpr
      (show ¬ p ∣ e by intro hh; have := Nat.le_of_dvd he hh; omega) |>.symm
    have last := (edge_dvd_right_square K (1+d+s+t) e).mp (by rwa [hn])
    rw [hn] at last
    refine ⟨hd,hs,ht,he,hn,?_,(edge_dvd_left_square ..).mp h₂,?_,
      (hecop.pow_right 2).dvd_of_dvd_mul_right last⟩
    · simpa using (edge_dvd_left_square ..).mp h₁
    · rw [show p-e=1+d+s+t by omega]; exact (edge_dvd_right_square ..).mp h₃
  · rintro ⟨hd,hs,ht,he,hn,h₁,h₂,h₃,h₄⟩
    refine ⟨hd,hs,ht,he,hn,dvd_mul_of_dvd_left (by simpa using h₁) _,
      (edge_dvd_left_square ..).mpr h₂,(edge_dvd_right_square ..).mpr ?_,
      (h₄.trans (dvd_mul_right K _)).trans (dvd_mul_right _ _)⟩
    simpa [show p-e=1+d+s+t by omega] using h₃

theorem targets_of_fourEdges {K p d s t e : ℕ} (hK : 0<K) (hp : p=5*K+1)
    (h : FourEdges K p d s t e) : Egyptian 5 p 4 ∧ Egyptian 6 p 5 := by
  obtain ⟨hd,hs,ht,he,hn,h₁,h₂,h₃,h₄⟩ := h
  have H : DivisorPath K 1 p [_ , _, _, _] :=
    .edge (b:=1+d) (by decide) (by omega) (by simpa using h₁) <|
    .edge (b:=1+d+s) (by omega) (by omega) (by simpa using h₂) <|
    .edge (b:=1+d+s+t) (by omega) (by omega) (by simpa using h₃) <|
    .edge (b:=p) (by omega) (by omega) (by rwa [show p-(1+d+s+t)=e by omega]) (.stop p)
  have H₅ := egyptian_of_divisorPath hK hp H
  exact ⟨H₅,five_to_six (by omega) H₅⟩

end ErdosStraus
