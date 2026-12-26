import OMAReductions.R_oeis_a094087_R1_H1_R3

/-!
# A094087. Crossing numbers of two permutations and a Hall condition

Credit: @billylubanski with Codex (GPT-6). Richard Bean's conjecture,
stated by Sudharsan Rajendiran. Initial reduction by @Hiphex.

H1 and H2 are the two smallest admissible board sizes. H3 is a discrete
intersection inequality for two families of paths on any square torus.
H4 asks for a smallest cover with simultaneous Hall inequalities. Each
family of five candidates consists of the possible servers of a diagonal
corner of a center. The two matchings may be chosen independently once
the common cover is fixed. Arbitrary covers need not have this property.

A short move of either permutation uses excess at occupied sites or at a
specified empty intermediate site. The excess budget restricts the four
integral winding coordinates to a narrow range. Counting crossings then
excludes both possible sums of coordinates for any smaller cover.
-/

namespace OMA.R_oeis_a094087_R1_H1_R3_H2_R1

open Finset OMA.S_oeis_a094087

/-- The sixteen by sixteen base case. -/
def H1 : Prop :=
  ∀ D : Finset (ZMod 16 × ZMod 16), (∀ v, ∃ p ∈ D, p = v ∨ Adj p v) → 56 ≤ D.card

/-- The twenty-one by twenty-one board. -/
def H2 : Prop :=
  ∀ D : Finset (ZMod 21 × ZMod 21), (∀ v, ∃ p ∈ D, p = v ∨ Adj p v) → 95 ≤ D.card

/-- Discrete crossing bound. Both finite sets and all nonzero step lengths are arbitrary. -/
def H3 : Prop :=
  ∀ {m : ℕ} [NeZero m]
    (S T : Finset (ZMod m × ZMod m))
    (dx dy ex ey : ZMod m × ZMod m → ℕ)
    (_hS : Set.BijOn (fun p : ZMod m × ZMod m =>
      (p.1 + (dx p : ZMod m), p.2 + (dy p : ZMod m))) ↑S ↑S)
    (_hT : Set.BijOn (fun p : ZMod m × ZMod m =>
      (p.1 + (ex p : ZMod m), p.2 - (ey p : ZMod m))) ↑T ↑T)
    (_hs : ∀ p ∈ S, 0 < dx p + dy p)
    (_ht : ∀ p ∈ T, 0 < ex p + ey p)
    {α β γ δ : ℕ}
    (_ha : ∑ p ∈ S, dx p = m*α) (_hb : ∑ p ∈ S, dy p = m*β)
    (_hc : ∑ p ∈ T, ex p = m*γ) (_hd : ∑ p ∈ T, ey p = m*δ),
    ((S ∩ T).filter (fun p => 0 < dx p ∧ 0 < dy p)).card ≤ α*δ+β*γ ∧
    ((S ∩ T).filter (fun p => 0 < ex p ∧ 0 < ey p)).card ≤ α*δ+β*γ

/-- A minimum cover can be chosen so that for either of the two eastern
corners, every subfamily has at least as many distinct available servers
as there are members of the subfamily. -/
def H4 : Prop :=
  ∀ r : ℕ, 5 ≤ r →
    let m := 5*r+1
    ∃ E : Finset (ZMod m × ZMod m),
      (∀ v, ∃ p ∈ E, p = v ∨ Adj p v) ∧
      (∀ U : Finset (ZMod m × ZMod m), (∀ v, ∃ p ∈ U, p = v ∨ Adj p v) → E.card ≤ U.card) ∧
      ∀ t : ZMod m, t = 1 ∨ t = -1 →
        ∀ A : Finset ↥E, A.card ≤ (A.biUnion fun p => E ∩
          {(p.val.1+1,p.val.2), (p.val.1,p.val.2+t), (p.val.1+1,p.val.2+t),
           (p.val.1+1,p.val.2+2*t), (p.val.1+2,p.val.2+t)}).card

section Paths
variable {m : ℕ} [NeZero m]

/- For a permutation on a finite set the sum of the coordinate changes
   is zero modulo m. This works for either direction of a coordinate. -/
omit [NeZero m] in
private theorem coordinate_sum (D : Finset ((ZMod m × ZMod m)))
    (f : (ZMod m × ZMod m) → (ZMod m × ZMod m)) (hf : Set.BijOn f ↑D ↑D)
    (g : (ZMod m × ZMod m) → ZMod m) (a : (ZMod m × ZMod m) → ℕ)
    (h : (∀ p ∈ D, g (f p) = g p + (a p : ZMod m)) ∨
         (∀ p ∈ D, g p = g (f p) + (a p : ZMod m))) :
    ∃ k : ℕ, (∑ p ∈ D, a p) = m*k := by
  have hb : ∑ p ∈ D, g (f p) = ∑ p ∈ D, g p :=
    sum_nbij _ hf.1 hf.2.1 hf.2.2 (fun _ _ => rfl)
  have hzero : ((∑ p ∈ D, a p : ℕ) : ZMod m) = 0 := by
    rw [Nat.cast_sum]
    rcases h with h | h
    · have ht := sum_congr (s₂ := D) rfl h
      rw [hb, sum_add_distrib] at ht
      exact add_left_cancel (ht.symm.trans (add_zero _).symm)
    · have ht := sum_congr (s₂ := D) rfl h
      rw [sum_add_distrib, hb] at ht
      exact add_left_cancel (ht.symm.trans (add_zero _).symm)
  exact (ZMod.natCast_eq_zero_iff _ _).mp hzero

private theorem move_size (i j : ℕ)
    (h : (i,j) = (1,0) ∨ (i,j) = (0,1) ∨ (i,j) = (1,1) ∨
       (i,j) = (1,2) ∨ (i,j) = (2,1)) :
    0 < i+j ∧ i+j ≤ 1+2*(if 0 < i ∧ 0 < j then 1 else 0) := by
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

omit [NeZero m] in
private theorem total_size (D : Finset ((ZMod m × ZMod m))) (x y : (ZMod m × ZMod m) → ℕ)
    (h : ∀ p ∈ D, (x p, y p) = (1,0) ∨ (x p, y p) = (0,1) ∨
      (x p, y p) = (1,1) ∨ (x p, y p) = (1,2) ∨ (x p, y p) = (2,1))
    {c : ℕ} (hc : ((D ∩ D).filter (fun p => 0 < x p ∧ 0 < y p)).card ≤ c) :
    (∑ p ∈ D, x p) + (∑ p ∈ D, y p) ≤ D.card + 2*c := by
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ p ∈ D, (1+2*(if 0 < x p ∧ 0 < y p then 1 else 0)) :=
      sum_le_sum (fun p hp => (move_size _ _ (h p hp)).2)
    _ = D.card + 2*(D.filter (fun p => 0 < x p ∧ 0 < y p)).card := by
      rw [sum_add_distrib, ← mul_sum, sum_boole]
      simp
    _ ≤ _ := by
      rw [inter_self] at hc
      omega

/-- Upper bounds for the total lengths of the two diagonal permutations. -/
private theorem winding (hcross : H3) {m : ℕ} [NeZero m]
    (D : Finset (ZMod m × ZMod m))
    (dx dy ex ey : ZMod m × ZMod m → ℕ)
    (hS : Set.BijOn (fun p : ZMod m × ZMod m =>
      (p.1 + (dx p : ZMod m), p.2 + (dy p : ZMod m))) ↑D ↑D)
    (hT : Set.BijOn (fun p : ZMod m × ZMod m =>
      (p.1 + (ex p : ZMod m), p.2 - (ey p : ZMod m))) ↑D ↑D)
    (hpos : ∀ p ∈ D, (dx p, dy p) = (1,0) ∨ (dx p, dy p) = (0,1) ∨
      (dx p, dy p) = (1,1) ∨ (dx p, dy p) = (1,2) ∨ (dx p, dy p) = (2,1))
    (hneg : ∀ p ∈ D, (ex p, ey p) = (1,0) ∨ (ex p, ey p) = (0,1) ∨
      (ex p, ey p) = (1,1) ∨ (ex p, ey p) = (1,2) ∨ (ex p, ey p) = (2,1)) :
    ∃ α β γ δ : ℕ,
      (∑ p ∈ D, dx p) = m*α ∧ (∑ p ∈ D, dy p) = m*β ∧
      (∑ p ∈ D, ex p) = m*γ ∧ (∑ p ∈ D, ey p) = m*δ ∧
      m*(α+β) ≤ D.card+2*(α*δ+β*γ) ∧
      m*(γ+δ) ≤ D.card+2*(α*δ+β*γ) := by
  obtain ⟨α,ha⟩ := coordinate_sum D _ hS Prod.fst dx (Or.inl (fun _ _ => rfl))
  obtain ⟨β,hb⟩ := coordinate_sum D _ hS Prod.snd dy (Or.inl (fun _ _ => rfl))
  obtain ⟨γ,hc⟩ := coordinate_sum D _ hT Prod.fst ex (Or.inl (fun _ _ => rfl))
  obtain ⟨δ,hd⟩ := coordinate_sum D _ hT Prod.snd ey
    (Or.inr (fun p _ => (sub_add_cancel p.2 (ey p : ZMod m)).symm))
  have hs := fun p hp => (move_size _ _ (hpos p hp)).1
  have ht := fun p hp => (move_size _ _ (hneg p hp)).1
  obtain ⟨h₁,h₂⟩ := hcross D D dx dy ex ey hS hT hs ht ha hb hc hd
  refine ⟨α,β,γ,δ,ha,hb,hc,hd,?_,?_⟩
  · rw [mul_add, ← ha, ← hb]
    exact total_size D dx dy hpos h₁
  · rw [mul_add, ← hc, ← hd]
    exact total_size D ex ey hneg h₂


end Paths

/- For a pair of diagonal permutations the coordinate totals are multiples
of the side length. Even one unit of winding therefore matters. -/
private theorem split_bounds {r m k n x y a b : ℕ}
    (_hr : 3 ≤ r) (hm : m = 5*r+1) (hn : n = m*r+k) (hk : k+2 ≤ 3*r)
    (h1 : 3*n + m*m ≤ m*(a+b) + 5*n)
    (h2 : m*(a+b) ≤ 3*n)
    (h3 : m*(a+b) ≤ n+2*(m*a)) (h4 : m*(a+b) ≤ n+2*(m*b))
    (h5 : n ≤ m*a+y) (h6 : n ≤ m*b+x) :
    3*r ≤ a+b ∧ a+b ≤ 3*r+1 ∧ r ≤ a ∧ a ≤ 2*r ∧ r ≤ b ∧ b ≤ 2*r ∧
    (y < k → r < a) ∧ (x < k → r < b) := by
  have hl : 3*r ≤ a+b := by
    by_contra! he
    have hi := Nat.mul_le_mul_left m (show a+b+1 ≤ 3*r by omega)
    rw [hn, hm] at h1
    rw [hm] at hi
    linarith only [hi,h1,hk,_hr]
  have hu : a+b ≤ 3*r+1 := by
    by_contra! he
    have hi := Nat.mul_le_mul_left m (show 3*r+2 ≤ a+b by omega)
    rw [hn, hm] at h2
    rw [hm] at hi
    linarith only [hi,h2,hk,_hr]
  have bound (i : ℕ) (hi : m*(a+b) ≤ n+2*(m*i)) : a+b ≤ r+2*i := by
    by_contra! hf
    have hg := Nat.mul_le_mul_left m (show r+2*i+1 ≤ a+b by omega)
    rw [hn] at hi
    linarith only [hg,hi,hm,hk,_hr]
  have strict (i z : ℕ) (hi : n ≤ m*i+z) (hz : z < k) : r < i := by
    by_contra! hf
    rw [hn] at hi
    have hg := Nat.mul_le_mul_left m hf
    omega
  have := bound a h3
  have := bound b h4
  exact ⟨hl,hu,by omega,by omega,by omega,by omega,strict a y h5,strict b x h6⟩

private theorem penalty {r a b c d : ℤ} (hr : 3 ≤ r)
    (hs : a+b = 3*r) (ht : c+d = 3*r)
    (ha : r+1 ≤ a) (hc : r+1 ≤ c) (ha' : a ≤ 2*r) (hc' : c ≤ 2*r) :
    r ≤ (2*r-a)*(2*r-c)+(2*r-b)*(2*r-d) := by
  have hb : 2*r-b = a-r := by omega
  have hd : 2*r-d = c-r := by omega
  rw [hb,hd]
  have hz := mul_nonneg (show 0 ≤ a-r-1 by omega) (show 0 ≤ c-r-1 by omega)
  by_cases he : 3*r+1 ≤ a+c
  · have hw := mul_nonneg (show 0 ≤ 2*r-a by omega) (show 0 ≤ 2*r-c by omega)
    linarith only [hw,he,hz]
  · have hw := mul_nonneg (show 0 ≤ 2*r-a-1 by omega) (show 0 ≤ 2*r-c-1 by omega)
    linarith only [hw,hz,hr]

private theorem impossible {r a b c d k : ℤ} (hr : 3 ≤ r) (hk : k+2 ≤ 3*r)
    (hs : 3*r ≤ a+b) (ht : 3*r ≤ c+d) (hs' : a+b ≤ 3*r+1) (ht' : c+d ≤ 3*r+1)
    (ha : a ≤ 2*r) (hb : b ≤ 2*r) (hc : c ≤ 2*r) (hd : d ≤ 2*r)
    (hxy : (r < a ∧ r < c) ∨ (r < b ∧ r < d))
    (hsu : (5*r+1)*(a+b) ≤ (5*r+1)*r+k+2*(a*d+b*c))
    (htu : (5*r+1)*(c+d) ≤ (5*r+1)*r+k+2*(a*d+b*c)) : False := by
  have he : a*d+b*c + ((2*r-a)*(2*r-c)+(2*r-b)*(2*r-d)) =
      4*r*r+(a+b-2*r)*(c+d-2*r) := by ring
  have hup : a*d+b*c ≤ 5*r*r+2*r+1 := by
    have hu := mul_le_mul (show a+b-2*r ≤ r+1 by omega) (show c+d-2*r ≤ r+1 by omega)
      (show 0 ≤ c+d-2*r by omega) (show 0 ≤ r+1 by omega)
    have hx := mul_nonneg (show 0 ≤ 2*r-a by omega) (show 0 ≤ 2*r-c by omega)
    have hy := mul_nonneg (show 0 ≤ 2*r-b by omega) (show 0 ≤ 2*r-d by omega)
    linarith only [hu,hx,hy,he]
  have heq (u : ℤ) (hl : 3*r ≤ u) (hu : u ≤ 3*r+1)
      (hi : (5*r+1)*u ≤ (5*r+1)*r+k+2*(a*d+b*c)) : u = 3*r := by
    by_contra hn
    rw [show u = 3*r+1 by omega] at hi
    linarith only [hi,hup,hk]
  have es := heq _ hs hs' hsu
  have et := heq _ ht ht' htu
  have hpen : r ≤ (2*r-a)*(2*r-c)+(2*r-b)*(2*r-d) := by
    rcases hxy with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact penalty hr es et (by omega) (by omega) ha hc
    · rw [add_comm]
      exact penalty hr (by omega) (by omega) (by omega) (by omega) hb hd
  rw [es,et] at he
  rw [es] at hsu
  linarith only [he,hsu,hpen,hk,hr]

theorem arithmetic {r m k n x y a b c d : ℕ}
    (hr : 3 ≤ r) (hm : m = 5*r+1) (hn : n = m*r+k) (hk : k+2 ≤ 3*r)
    (hw : m*m+2*x+2*y ≤ 5*n)
    (hp : 3*n + m*m ≤ m*(a+b) + 5*n ∧ m*(a+b) ≤ 3*n ∧
      m*(a+b) ≤ n+2*(m*a) ∧ m*(a+b) ≤ n+2*(m*b) ∧ n ≤ m*a+y ∧ n ≤ m*b+x)
    (hq : 3*n + m*m ≤ m*(c+d) + 5*n ∧ m*(c+d) ≤ 3*n ∧
      m*(c+d) ≤ n+2*(m*c) ∧ m*(c+d) ≤ n+2*(m*d) ∧ n ≤ m*c+y ∧ n ≤ m*d+x)
    (hsu : m*(a+b) ≤ n+2*(a*d+b*c)) (htu : m*(c+d) ≤ n+2*(a*d+b*c)) : False := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hp
  obtain ⟨i1,i2,i3,i4,i5,i6⟩ := hq
  obtain ⟨hs,hs',_,ha,_,hb,ha',hb'⟩ := split_bounds hr hm hn hk h1 h2 h3 h4 h5 h6
  obtain ⟨ht,ht',_,hc,_,hd,hc',hd'⟩ := split_bounds hr hm hn hk i1 i2 i3 i4 i5 i6
  have hxy : (r < a ∧ r < c) ∨ (r < b ∧ r < d) := by
    have hu : y < k ∨ x < k := by
      rw [hn,hm] at hw
      by_contra! h
      linarith only [hw,h.1,h.2,hk,hr]
    exact hu.imp (fun h => ⟨ha' h,hc' h⟩) (fun h => ⟨hb' h,hd' h⟩)
  rw [hn,hm] at hsu htu
  zify at hr hk hs ht hs' ht' ha hb hc hd hxy hsu htu
  exact impossible hr hk hs ht hs' ht' ha hb hc hd hxy hsu htu


section Waste
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]


omit [AddCommGroup G] in
private theorem restricted (D : Finset G) (f : G → ℕ) :
    ∑ p, (if p ∈ D then (1:ℕ) else 0)*f p = ∑ p ∈ D, f p := by
  simp only [ite_mul,one_mul,zero_mul,←sum_filter]
  congr
  ext
  simp

omit [AddCommGroup G] in
private theorem total (D : Finset G) : ∑ p, (if p ∈ D then (1:ℕ) else 0) = D.card := by
  simp

omit [DecidableEq G] in
private theorem trans_sum (s : G) (f : G → ℕ) :
    ∑ p, f (p+s) = ∑ p, f p :=
  Equiv.sum_comp (Equiv.addRight s) f

private theorem back_pair (D : Finset G) (s : G) :
    ∑ p ∈ D, (if p-s ∈ D then (1:ℕ) else 0) = ∑ p ∈ D, (if p+s ∈ D then (1:ℕ) else 0) := by
  rw [←restricted D (fun p => (if p-s ∈ D then (1:ℕ) else 0)), ←restricted D (fun p => (if p+s ∈ D then (1:ℕ) else 0)),
      ←trans_sum s (fun p => (if p ∈ D then (1:ℕ) else 0) * (if p-s ∈ D then (1:ℕ) else 0))]
  simp only [add_sub_cancel_right,mul_comm]

private theorem waste (D : Finset G) (e t : G)
    (h : ∀ p : G, p ∈ D ∨ p+e ∈ D ∨ p-e ∈ D ∨ p+t ∈ D ∨ p-t ∈ D) :
    Fintype.card G + 2*(∑ p ∈ D, (if p+e ∈ D then (1:ℕ) else 0)) + 2*(∑ p ∈ D, (if p+t ∈ D then (1:ℕ) else 0)) +
      (∑ p ∈ D, (1-(if p+e ∈ D then (1:ℕ) else 0))*(if p+e+t ∈ D then (1:ℕ) else 0)) ≤ 5*D.card := by
  have point (p : G) : 1 + (if p ∈ D then (1:ℕ) else 0) * (if p+e ∈ D then (1:ℕ) else 0) + (if p ∈ D then (1:ℕ) else 0) * (if p-e ∈ D then (1:ℕ) else 0)
      + (if p ∈ D then (1:ℕ) else 0) * (if p+t ∈ D then (1:ℕ) else 0) + (if p ∈ D then (1:ℕ) else 0) * (if p-t ∈ D then (1:ℕ) else 0)
      + (if p-e ∈ D then (1:ℕ) else 0) * ((1-(if p ∈ D then (1:ℕ) else 0))*(if p+t ∈ D then (1:ℕ) else 0)) ≤
      (if p ∈ D then (1:ℕ) else 0) + (if p+e ∈ D then (1:ℕ) else 0) + (if p-e ∈ D then (1:ℕ) else 0) + (if p+t ∈ D then (1:ℕ) else 0) + (if p-t ∈ D then (1:ℕ) else 0) := by
    by_cases hp : p ∈ D
    · simp [hp]
    · by_cases ha : p-e ∈ D
      · simp [hp,ha]
        omega
      · have hh := h p
        simp [hp,ha] at hh
        rcases hh with h₁|h₁|h₁ <;> simp [hp,ha,h₁] <;> omega
  have hp := sum_le_sum (s := univ) (fun p _ => point p)
  have diagonal :
      (∑ p, (if p-e ∈ D then (1:ℕ) else 0)*((1-(if p ∈ D then (1:ℕ) else 0))*(if p+t ∈ D then (1:ℕ) else 0))) =
      ∑ p ∈ D, (1-(if p+e ∈ D then (1:ℕ) else 0))*(if p+e+t ∈ D then (1:ℕ) else 0) := by
    rw [←trans_sum e (fun p => (if p-e ∈ D then (1:ℕ) else 0)*((1-(if p ∈ D then (1:ℕ) else 0))*(if p+t ∈ D then (1:ℕ) else 0)))]
    simp only [add_sub_cancel_right,restricted]
  have sub_sum (s : G) : ∑ p, (if p-s ∈ D then (1:ℕ) else 0) = D.card := by
    simpa only [sub_eq_add_neg, total] using trans_sum (-s) (fun p => if p ∈ D then (1:ℕ) else 0)
  have add_sum (s : G) : (∑ p, if p+s ∈ D then (1:ℕ) else 0) = D.card := by
    exact (trans_sum s (fun p => if p ∈ D then (1:ℕ) else 0)).trans (total D)
  simp only [sum_add_distrib,diagonal,restricted,back_pair,add_sum,sub_sum,total,
    sum_const,card_univ,smul_eq_mul,mul_one] at hp
  omega



private theorem movement (D : Finset G) (e t : G) (u v : G → ℕ)
    (h : ∀ p : G, p ∈ D ∨ p+e ∈ D ∨ p-e ∈ D ∨ p+t ∈ D ∨ p-t ∈ D)
    (hd : ∀ p ∈ D, (u p,v p) = (1,0) ∨ (u p,v p) = (0,1) ∨
         (u p,v p) = (1,1) ∨ (u p,v p) = (1,2) ∨ (u p,v p) = (2,1))
    (hit : ∀ p ∈ D, p + u p • e + v p • t ∈ D)
    {m a b : ℕ} (hcard : Fintype.card G = m*m)
    (ha : ∑ p ∈ D, u p = m*a) (hb : ∑ p ∈ D, v p = m*b) :
    3*D.card + m*m ≤ m*(a+b) + 5*D.card ∧ m*(a+b) ≤ 3*D.card ∧
    m*(a+b) ≤ D.card+2*(m*a) ∧ m*(a+b) ≤ D.card+2*(m*b) ∧
    D.card ≤ m*a + (∑ p ∈ D, (if p+t ∈ D then (1:ℕ) else 0)) ∧ D.card ≤ m*b + (∑ p ∈ D, (if p+e ∈ D then (1:ℕ) else 0)) := by
  have hpoint (p : G) (hp : p ∈ D) :
      3 ≤ u p + v p + 2*(if p+e ∈ D then (1:ℕ) else 0) + 2*(if p+t ∈ D then (1:ℕ) else 0) + (1-(if p+e ∈ D then (1:ℕ) else 0))*(if p+e+t ∈ D then (1:ℕ) else 0) ∧
      u p + v p ≤ 3 ∧ u p + v p ≤ 1+2*u p ∧ u p + v p ≤ 1+2*v p ∧
      1 ≤ u p + (if p+t ∈ D then (1:ℕ) else 0) ∧ 1 ≤ v p + (if p+e ∈ D then (1:ℕ) else 0) := by
    have hi := hit p hp
    rcases hd p hp with h₁|h₁|h₁|h₁|h₁ <;> obtain ⟨hx,hy⟩ := Prod.mk.inj h₁ <;>
      simp only [hx,hy,one_smul,zero_smul,add_zero] at hi ⊢
    · simp [hi]
    · simp [hi]
      omega
    · by_cases he : p+e ∈ D <;> simp [he,hi]
      omega
    · simp
      omega
    · simp
      omega
  have e1 := sum_le_sum (s := D) (fun p hp => (hpoint p hp).1)
  have e2 := sum_le_sum (s := D) (fun p hp => (hpoint p hp).2.1)
  have e3 := sum_le_sum (s := D) (fun p hp => (hpoint p hp).2.2.1)
  have e4 := sum_le_sum (s := D) (fun p hp => (hpoint p hp).2.2.2.1)
  have e5 := sum_le_sum (s := D) (fun p hp => (hpoint p hp).2.2.2.2.1)
  have e6 := sum_le_sum (s := D) (fun p hp => (hpoint p hp).2.2.2.2.2)
  have ew := waste D e t h
  rw [hcard] at ew
  simp only [sum_add_distrib,←mul_sum,ha,hb,sum_const,smul_eq_mul,mul_one] at e1 e2 e3 e4 e5 e6
  rw [mul_add]
  omega

end Waste

open OMA.S_oeis_a094087
private theorem obstruction (hcross : H3) {r m : ℕ} [NeZero m] (hr : 3 ≤ r) (hm : m = 5*r+1)
    (D : Finset (ZMod m × ZMod m)) (hD : ∀ z, ∃ p ∈ D, p = z ∨ Adj p z)
    (hhi : D.card+2 ≤ m*r+3*r)
    (dx dy ex ey : ZMod m × ZMod m → ℕ)
    (hS : Set.BijOn (fun p : ZMod m × ZMod m =>
      (p.1 + (dx p : ZMod m), p.2 + (dy p : ZMod m))) ↑D ↑D)
    (hT : Set.BijOn (fun p : ZMod m × ZMod m =>
      (p.1 + (ex p : ZMod m), p.2 - (ey p : ZMod m))) ↑D ↑D)
    (hpos : ∀ p ∈ D, (dx p, dy p) = (1,0) ∨ (dx p, dy p) = (0,1) ∨
      (dx p, dy p) = (1,1) ∨ (dx p, dy p) = (1,2) ∨ (dx p, dy p) = (2,1))
    (hneg : ∀ p ∈ D, (ex p, ey p) = (1,0) ∨ (ex p, ey p) = (0,1) ∨
      (ex p, ey p) = (1,1) ∨ (ex p, ey p) = (1,2) ∨ (ex p, ey p) = (2,1)) : False := by
  let e : ZMod m × ZMod m := (1,0)
  let t : ZMod m × ZMod m := (0,1)
  have cover (p : ZMod m × ZMod m) : p ∈ D ∨ p+e ∈ D ∨ p-e ∈ D ∨ p+t ∈ D ∨ p-t ∈ D := by
    obtain ⟨q,hq,hc⟩ := hD p
    rcases hc with he|⟨hx,hy|hy⟩|⟨hy,hx|hx⟩
    · exact .inl (he ▸ hq)
    · exact .inr (.inr (.inr (.inl ((show q = p+t from Prod.ext (by simp [t,hx]) hy) ▸ hq))))
    · exact .inr (.inr (.inr (.inr ((show q = p-t from Prod.ext (by simp [t,hx]) hy) ▸ hq))))
    · exact .inr (.inl ((show q = p+e from Prod.ext hx (by simp [e,hy])) ▸ hq))
    · exact .inr (.inr (.inl ((show q = p-e from Prod.ext hx (by simp [e,hy])) ▸ hq)))
  have cover' (p : ZMod m × ZMod m) : p ∈ D ∨ p+e ∈ D ∨ p-e ∈ D ∨ p+(-t) ∈ D ∨ p-(-t) ∈ D := by
    rw [sub_neg_eq_add,←sub_eq_add_neg]
    exact (cover p).imp_right (fun h => h.imp_right (fun g => g.imp_right Or.symm))
  have card : Fintype.card (ZMod m × ZMod m) = m*m := by
    rw [Fintype.card_prod,ZMod.card]
  have pos (p) (hp : p ∈ D) : p + dx p • e + dy p • t ∈ D := by
    have hEq : p + dx p • e + dy p • t = (p.1 + (dx p : ZMod m), p.2 + (dy p : ZMod m)) := by
      ext <;> simp [e,t,nsmul_eq_mul]
    rw [hEq]
    exact hS.mapsTo hp
  have neg (p) (hp : p ∈ D) : p + ex p • e + ey p • (-t) ∈ D := by
    have hEq : p + ex p • e + ey p • (-t) = (p.1 + (ex p : ZMod m), p.2 - (ey p : ZMod m)) := by
      ext <;> simp [e,t,nsmul_eq_mul,sub_eq_add_neg]
    rw [hEq]
    exact hT.mapsTo hp
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hi,hj⟩ := winding hcross D dx dy ex ey hS hT hpos hneg
  have P := movement D e t dx dy cover hpos pos card ha hb
  have Q := movement D e (-t) ex ey cover' hneg neg card hc hd
  simp only [←sub_eq_add_neg,back_pair] at Q
  have W := waste D e t cover
  rw [card] at W
  have hlo : m*r ≤ D.card := by
    have hs : m*m ≤ 5*D.card := by omega
    have ht := congrArg (m * ·) hm
    linarith only [hs,ht, Nat.zero_le m]
  exact arithmetic (k := D.card-m*r) hr hm (by omega) (by omega)
    (le_trans (Nat.le_add_right _ _) W) P Q hi hj


private theorem servers {m : ℕ} (E : Finset (ZMod m × ZMod m)) (t : ZMod m)
    (hall : ∀ A : Finset ↥E, A.card ≤ (A.biUnion fun p => E ∩
          {(p.val.1+1,p.val.2), (p.val.1,p.val.2+t), (p.val.1+1,p.val.2+t),
           (p.val.1+1,p.val.2+2*t), (p.val.1+2,p.val.2+t)}).card) :
    ∃ x y : ZMod m × ZMod m → ℕ, Set.BijOn
        (fun p : ZMod m × ZMod m => (p.1+(x p : ZMod m), p.2+(y p : ZMod m)*t)) ↑E ↑E ∧
      ∀ p ∈ E, (x p,y p) = (1,0) ∨ (x p,y p) = (0,1) ∨ (x p,y p) = (1,1) ∨
         (x p,y p) = (1,2) ∨ (x p,y p) = (2,1) := by
  let B (p : ↥E) := E ∩
    {(p.val.1+1,p.val.2), (p.val.1,p.val.2+t), (p.val.1+1,p.val.2+t),
     (p.val.1+1,p.val.2+2*t), (p.val.1+2,p.val.2+t)}
  obtain ⟨f,fi,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  have steps (p : ↥E) : ∃ i j : ℕ, (p.val.1+(i : ZMod m),p.val.2+(j : ZMod m)*t) = f p ∧
      ((i,j) = (1,0) ∨ (i,j) = (0,1) ∨ (i,j) = (1,1) ∨ (i,j) = (1,2) ∨ (i,j) = (2,1)) := by
    have hm := (mem_inter.mp (hf p)).2
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with h|h|h|h|h
    · exact ⟨1,0,by simp [h]⟩
    · exact ⟨0,1,by simp [h]⟩
    · exact ⟨1,1,by simp [h]⟩
    · exact ⟨1,2,by simp [h]⟩
    · exact ⟨2,1,by simp [h]⟩
  choose a b hab using steps
  let x (p : ZMod m × ZMod m) := if hp : p ∈ E then a ⟨p,hp⟩ else 0
  let y (p : ZMod m × ZMod m) := if hp : p ∈ E then b ⟨p,hp⟩ else 0
  let g (p : ZMod m × ZMod m) := (p.1+(x p : ZMod m), p.2+(y p : ZMod m)*t)
  have he (p) (hp : p ∈ E) : g p = f ⟨p,hp⟩ := by
    simpa only [g,x,y,dif_pos hp] using (hab ⟨p,hp⟩).1
  have gm : Set.MapsTo g ↑E ↑E := by
    intro p hp
    rw [he p hp]
    exact (mem_inter.mp (hf _)).1
  refine ⟨x,y,(E.finite_toSet.injOn_iff_bijOn_of_mapsTo gm).mp ?_,?_⟩
  · intro p hp q hq heq
    rw [he p hp,he q hq] at heq
    exact congrArg Subtype.val (fi heq)
  · intro p hp
    simpa only [x,y,dif_pos hp] using (hab ⟨p,hp⟩).2


theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a094087_R1_H1_R3.H2 := by
  intro h16 h21 hc hh r hr m n D hD _ hupper
  exfalso
  by_cases he : r = 3
  · subst r
    have hb := h16 D hD
    change D.card+2 ≤ 16*3+3*3 at hupper
    omega
  by_cases he' : r = 4
  · subst r
    have hb := h21 D hD
    change D.card+2 ≤ 21*4+3*4 at hupper
    omega
  obtain ⟨E,hE,hmin,hall⟩ := hh r (by omega)
  have hsize := hmin D hD
  obtain ⟨x,y,hp,sp⟩ := servers E 1 (hall 1 (Or.inl rfl))
  obtain ⟨u,v,hq,sq⟩ := servers E (-1) (hall (-1) (Or.inr rfl))
  simp only [mul_one] at hp
  simp only [mul_neg,mul_one,←sub_eq_add_neg] at hq
  exact obstruction hc hr rfl E hE (le_trans (Nat.add_le_add_right hsize 2) hupper)
    x y u v hp hq sp sq

end OMA.R_oeis_a094087_R1_H1_R3_H2_R1
