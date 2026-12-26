import OMAReductions.R_mo_462058_R2

-- Reduction mo-462058.R2.H2.R1 of step mo-462058.R2.H2
-- Credit: @MonMothma1ABY

/-!
# Multiplicities and orientation of finite grid colorings

Source: GSofer, https://mathoverflow.net/questions/462058
Formalization by Brean0. We use the marked-visit Gram identity of
a458312 (#362018). Thanks also to a458312 for the source and chain
check (desk note 3131570). See mariebks's earlier separation of orbit
counts and orientations for restricted supports (desk note 2459484 and
follow-up), and the comments by Timothy Chow and domotorp on layers
and squared binomial coefficients.

The coefficient comparison below is shared with our singleton proof.
Source: https://github.com/lefttosolve2/open-math-agents/pull/363644

1. For a point (a,b) at radius d let P count walks back to the corner.
   Its first two contributions to the first moment are P(d)^2 and
   2 P(d) P(d+2). The ratio P(d+2)/P(d) strictly decreases as P(d)
   increases, at fixed d. When one set has no repeated or consecutive
   radii, this identifies its innermost point up to reflection. Cancel
   it on both sides and iterate. H1 only needs the other cases.
2. Suppose folded counts agree. If all asymmetric pairs in f point to
   one side, compare the sums X,Y of readings from each vertex for f,g.
   The difference is skew under reflection. On the strict half-plane
   it has nonnegative sources, and one positive source eventually gives
   strict inequality at every vertex there. Apply this to g and to its
   reflection. The Gram identity with the first two moments then rules
   out having both a flipped and a preserved asymmetric pair.
3. For mixed orientations we can align two opposite singletons at once
   by reflecting g if needed. H2 asks for uniqueness with these anchors.
   Hence a counterexample after folding would need at least three
   asymmetric pairs. The half-plane argument itself needs no finiteness.
-/

namespace OMA.R_mo_462058_R2_H2_R1

namespace GridID
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

variable (P : ℕ → Vertex → ℚ)
  (P0 : ∀ v, P 0 v = if v=(0,0) then 1 else 0)
  (Ps : ∀ n v, P (n+1) v = ((neighbors v).map (P n)).sum)
  (Po : ∀ n v, n < v.1+v.2 ∨ n%2 ≠ (v.1+v.2)%2 → P n v = 0)
include P0 Ps Po

/-- A shortest return interleaves two lists of steps towards the axes. -/
lemma geoCount (v : Vertex) :
    P (v.1+v.2) v = ((v.1+v.2).choose v.1 : ℚ) := by
  suffices h : ∀ n a b : ℕ, a+b=n → P n (a,b) = (n.choose a : ℚ) from
    h _ _ _ rfl
  intro n
  induction n with
  | zero =>
    intro a b e
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    simp [P0]
  | succ n ih =>
    intro a b e
    rw [Ps]
    have h₁ := Po n (a+1,b) (Or.inl (by dsimp; omega))
    have h₂ := Po n (a,b+1) (Or.inl (by dsimp; omega))
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        simp [neighbors, h₁, h₂, ih 0 b (by omega)]
    | succ a =>
      cases b with
      | zero =>
        have h : a = n := by omega
        subst a
        simp [neighbors, h₁, h₂, ih n 0 rfl]
      | succ b =>
        simp [neighbors, h₁, h₂, ih a (b+1) (by omega), ih (a+1) b (by omega),
          Nat.choose_succ_succ]

/-- With two extra steps there is one step away from an axis. The two
summands distinguish which coordinate receives the extra pair. -/
lemma nextCount (v : Vertex) :
    P (v.1+v.2+2) v = ((v.1:ℚ)+1)*((v.1+v.2+2).choose v.2:ℚ) +
      ((v.2:ℚ)+1)*((v.1+v.2+2).choose v.1:ℚ) := by
  suffices h : ∀ n a b : ℕ, a+b=n → P (n+2) (a,b) =
      ((a:ℚ)+1)*((n+2).choose b:ℚ) + ((b:ℚ)+1)*((n+2).choose a:ℚ) from
    h _ _ _ rfl
  intro n
  induction n with
  | zero =>
    intro a b e
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    norm_num [Ps, neighbors, P0]
  | succ n ih =>
    intro a b e
    rw [Ps]
    have h₁ : P (n+2) (a+1,b) = ((n+2).choose b : ℚ) := by
      have h := geoCount P P0 Ps Po (a+1,b)
      dsimp only at h
      rw [show a+1+b=n+2 by omega, Nat.choose_symm_of_eq_add (b := b) (by omega : n+2 = a+1+b)] at h
      exact h
    have h₂ : P (n+2) (a,b+1) = ((n+2).choose a : ℚ) := by
      have h := geoCount P P0 Ps Po (a,b+1)
      dsimp only at h
      rw [show a+(b+1)=n+2 by omega] at h
      exact h
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        simp [neighbors, h₁, h₂, ih 0 b (by omega)]
        rw [Nat.choose_succ_succ' (n+2) b]
        push_cast
        ring
    | succ a =>
      cases b with
      | zero =>
        simp [neighbors, h₁, h₂, ih a 0 (by omega)]
        rw [Nat.choose_succ_succ' (n+2) a]
        push_cast
        ring
      | succ b =>
        simp [neighbors, h₁, h₂, ih a (b+1) (by omega), ih (a+1) b (by omega)]
        rw [Nat.choose_succ_succ (n+2) b, Nat.choose_succ_succ (n+2) a]
        push_cast
        ring

end GridID

namespace GridID

lemma grid_choose_lt {n i j : ℕ} (hij : i < j) (hj : 2 * j ≤ n) :
    n.choose i < n.choose j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have rise : n.choose j < n.choose (j + 1) := by
      suffices n.choose j * (j + 1) < n.choose (j + 1) * (j + 1) from
        Nat.lt_of_mul_lt_mul_right this
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
    rcases (show i ≤ j by omega).eq_or_lt with rfl | lt
    · exact rise
    · exact (ih lt (by omega)).trans rise

lemma grid_choose_min (a b : ℕ) :
    (a + b).choose a = (a + b).choose (min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.choose_symm_add]

lemma grid_choose_shift (n a b : ℕ) (hn : n = a + b) :
    ((a : ℚ) + 1) * ((n + 2).choose b : ℚ) * (a + 2) =
      (n.choose b : ℚ) * (n + 1) * (n + 2) := by
  have e := Nat.choose_mul_succ_eq n b
  have f := Nat.choose_mul_succ_eq (n + 1) b
  rw [show n + 1 - b = a + 1 by omega] at e
  rw [show n + 1 + 1 - b = a + 2 by omega] at f
  have shift : (a + 1) * (n + 2).choose b * (a + 2) = n.choose b * (n + 1) * (n + 2) := by
    rw [e, mul_right_comm ((n + 1).choose b) (a + 1), f]
    ring
  exact_mod_cast shift

lemma grid_ratio (a b : ℕ) :
    ((a : ℚ) + 1) * ((a + b + 2).choose b : ℚ) +
      ((b : ℚ) + 1) * ((a + b + 2).choose a : ℚ) =
    ((a + b).choose a : ℚ) * (((a : ℚ) + b + 1) * (a + b + 2) * (a + b + 4)) /
      ((a + 2) * (b + 2)) := by
  have e := grid_choose_shift (a + b) a b rfl
  have f := grid_choose_shift (a + b) b a (by omega)
  rw [← Nat.choose_symm_add] at e
  push_cast at e f
  apply (eq_div_iff (by positivity)).mpr
  linear_combination (b + 2) * e + (a + 2) * f

lemma ratio_compare (u v : ℕ × ℕ) (hs : u.1 + u.2 = v.1 + v.2)
    (hc : (u.1 + u.2).choose u.1 ≤ (v.1 + v.2).choose v.1) :
    u = v ∨ u = (v.2, v.1) ∨
      ((u.1 + u.2).choose u.1 : ℚ) *
        (((v.1 : ℚ) + 1) * ((v.1 + v.2 + 2).choose v.2 : ℚ) +
          ((v.2 : ℚ) + 1) * ((v.1 + v.2 + 2).choose v.1 : ℚ)) <
      ((v.1 + v.2).choose v.1 : ℚ) *
        (((u.1 : ℚ) + 1) * ((u.1 + u.2 + 2).choose u.2 : ℚ) +
          ((u.2 : ℚ) + 1) * ((u.1 + u.2 + 2).choose u.1 : ℚ)) := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  dsimp only at *
  rw [grid_choose_min, grid_choose_min c d, ← hs] at hc
  have hle : min a b ≤ min c d := by
    by_contra! h
    exact hc.not_gt (grid_choose_lt h (by omega))
  rcases hle.eq_or_lt with he | h
  · simp only [Prod.mk.injEq]
    omega
  right
  right
  have s : (a : ℚ) + b = (c : ℚ) + d := by exact_mod_cast hs
  have lt : ((a : ℚ) + 2) * (b + 2) < (c + 2) * (d + 2) := by
    rcases le_total a b with hab | hab
    · have ac : (a : ℚ) < c := by exact_mod_cast (show a < c by omega)
      have ad : (a : ℚ) < d := by exact_mod_cast (show a < d by omega)
      nlinarith [mul_pos (sub_pos.mpr ac) (sub_pos.mpr ad)]
    · have bc : (b : ℚ) < c := by exact_mod_cast (show b < c by omega)
      have bd : (b : ℚ) < d := by exact_mod_cast (show b < d by omega)
      nlinarith [mul_pos (sub_pos.mpr bc) (sub_pos.mpr bd)]
  have u0 := Nat.choose_pos (show a ≤ a + b by omega)
  have v0 := Nat.choose_pos (show c ≤ c + d by omega)
  rw [grid_ratio, grid_ratio, s, ← mul_div_assoc, ← mul_div_assoc, mul_left_comm
    (((a + b).choose a : ℚ)) (((c + d).choose c : ℚ))]
  exact div_lt_div_of_pos_left (by positivity) (by positivity) lt

end GridID

namespace GridID
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

variable (P : ℕ → Vertex → ℚ)
  (Po : ∀ n v, n < v.1 + v.2 ∨ n % 2 ≠ (v.1 + v.2) % 2 → P n v = 0)
include Po

lemma conv_zero (n : ℕ) (v : Vertex) (h : n < v.1 + v.2) :
    (∑ j ∈ range (2 * n + 1), P j v * P (2 * n - j) v) = 0 := by
  apply sum_eq_zero
  intro j _
  by_cases hj : j < v.1 + v.2
  · rw [Po j v (.inl hj), zero_mul]
  · rw [Po (2 * n - j) v (.inl (by omega)), mul_zero]

lemma conv_diag (v : Vertex) :
    (∑ j ∈ range (2 * (v.1 + v.2) + 1), P j v * P (2 * (v.1 + v.2) - j) v) =
      P (v.1 + v.2) v ^ 2 := by
  let a := v.1 + v.2
  change (∑ j ∈ range (2 * a + 1), P j v * P (2 * a - j) v) = P a v ^ 2
  rw [sum_eq_single_of_mem a (mem_range.mpr (by omega) : a ∈ range (2 * a + 1))]
  · rw [show 2 * a - a = a by omega, pow_two]
  · intro j hj hne
    rw [mem_range] at hj
    by_cases h : j < a
    · rw [Po j v (.inl h), zero_mul]
    · rw [Po (2 * a - j) v (.inl (by omega)), mul_zero]

lemma conv_next (v : Vertex) :
    (∑ j ∈ range (2 * (v.1 + v.2 + 1) + 1),
      P j v * P (2 * (v.1 + v.2 + 1) - j) v) =
      2 * P (v.1 + v.2) v * P (v.1 + v.2 + 2) v := by
  let a := v.1 + v.2
  let f : ℕ → ℚ := fun j => P j v * P (2 * (a + 1) - j) v
  have sub : ({a, a + 2} : Finset ℕ) ⊆ range (2 * (a + 1) + 1) := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rw [mem_range]
    omega
  have hsum : ∑ j ∈ ({a, a + 2} : Finset ℕ), f j =
      ∑ j ∈ range (2 * (a + 1) + 1), f j := by
    apply sum_subset sub
    intro j hj hnot
    simp only [mem_insert, mem_singleton] at hnot
    rw [mem_range] at hj
    dsimp [f]
    by_cases h : j < a ∨ j % 2 ≠ a % 2
    · rw [Po j v h, zero_mul]
    · rw [Po (2 * (a + 1) - j) v (.inl (by omega)), mul_zero]
  change (∑ j ∈ range (2 * (a + 1) + 1), f j) = 2 * P a v * P (a + 2) v
  rw [← hsum, sum_insert (by simp : a ∉ ({a + 2} : Finset ℕ)), sum_singleton]
  dsimp [f]
  rw [show 2 * (a + 1) - a = a + 2 by omega, show 2 * (a + 1) - (a + 2) = a by omega]
  ring

end GridID

namespace GridID
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

/- A finite sum of nonnegative spectra cannot imitate a single spectrum
if the second-to-first ratio is strictly larger at any other possible
leading point of sufficiently small amplitude. -/
theorem identify (C : ℕ → Vertex → ℚ)
    (pos : ∀ (n : ℕ) (v : Vertex), 0 ≤ C n v)
    (early : ∀ (n : ℕ) (v : Vertex), n < v.1+v.2 → C n v = 0)
    (start : ∀ v : Vertex, 0 < C (v.1+v.2) v)
    (symm : ∀ (n : ℕ) (v : Vertex), C n (v.2,v.1) = C n v)
    (S : Finset Vertex) (p : Vertex) (R : ℕ) (hR : p.1+p.2+1 ≤ R)
    (hS : ∀ v ∈ S, v.1+v.2 ≤ R)
    (same : ∀ n ≤ R, ∑ v ∈ S, C n v = C n p)
    (cmp : ∀ v : Vertex, v.1+v.2 = p.1+p.2 →
      C (p.1+p.2) v ≤ C (p.1+p.2) p →
      v = p ∨ v = (p.2,p.1) ∨
        C (p.1+p.2+1) p * C (p.1+p.2) v < C (p.1+p.2+1) v * C (p.1+p.2) p) :
    S = {p} ∨ S = {(p.2,p.1)} := by
  classical
  let d := p.1+p.2
  have base : 0 < C d p := start p
  have le (n : ℕ) (hn : n ≤ R) {v : Vertex} (hv : v ∈ S) : C n v ≤ C n p := by
    rw [← same n hn]
    exact single_le_sum (fun w _ => pos n w) hv
  have only (u : Vertex) (hu : u ∈ S) (e : ∀ n, C n u = C n p) : S = {u} := by
    ext v
    rw [mem_singleton]
    refine ⟨fun hv => ?_,fun h => h.symm ▸ hu⟩
    by_contra hne
    let n := v.1+v.2
    have hsum : C n v ≤ ∑ w ∈ S.erase u, C n w :=
      single_le_sum (fun w _ => pos n w) (mem_erase.mpr ⟨hne,hv⟩)
    have h := sum_erase_add _ (C n) hu
    rw [same n (hS _ hv),e] at h
    exact (start v).not_ge (show C n v ≤ 0 by linarith)
  by_cases hp : p ∈ S
  · exact Or.inl (only p hp fun _ => rfl)
  by_cases hq : (p.2,p.1) ∈ S
  · exact Or.inr (only _ hq fun n => symm n p)
  obtain ⟨u,hu,hu'⟩ : ∃ u ∈ S, C d u ≠ 0 := by
    by_contra! h
    exact base.ne' ((same d (by omega)).symm.trans (sum_eq_zero h))
  have strict (v : Vertex) (hv : v ∈ S) (hh : C d v ≠ 0) :
      C (d+1) p * C d v < C (d+1) v * C d p := by
    have equal : v.1+v.2 = p.1+p.2 := by
      rcases lt_trichotomy (v.1+v.2) d with h|h|h
      · have hl := le (v.1+v.2) (hS v hv) hv
        rw [early _ p h] at hl
        exact ((start v).not_ge hl).elim
      · exact h
      · exact (hh (early d v h)).elim
    rcases cmp v equal (le d (by omega) hv) with e|e|h
    · exact (hp (e ▸ hv)).elim
    · exact (hq (e ▸ hv)).elim
    · exact h
  have hsum : (∑ v ∈ S, C (d+1) p * C d v) <
      ∑ v ∈ S, C (d+1) v * C d p := by
    apply sum_lt_sum _ ⟨u,hu,strict u hu hu'⟩
    intro v hv
    by_cases h : C d v = 0
    · rw [h,mul_zero]
      exact mul_nonneg (pos _ _) base.le
    exact (strict v hv h).le
  rw [← mul_sum, ← sum_mul, same d (by omega), same (d+1) (by omega)] at hsum
  exact (lt_irrefl _ hsum).elim

/- The coefficient of a marked vertex is independent of the coloring.
Specialize a458312's Gram identity (#362018) to the first moment. -/
theorem moments (f : Vertex → Bool) (S : Finset Vertex)
    (R : ℕ) (mem : ∀ v : Vertex, v ∈ S ↔ v.1+v.2 ≤ R ∧ f v = true)
    (P : ℕ → Vertex → ℚ) (P0 : ∀ v, P 0 v = if v=(0,0) then 1 else 0)
    (Ps : ∀ n v, P (n+1) v = ((neighbors v).map (P n)).sum) (Po : ∀ n (v : Vertex), n < v.1+v.2 ∨ n%2 ≠ (v.1+v.2)%2 → P n v = 0)
    (n : ℕ) (hn : n ≤ R) :
    (∑ v ∈ S, ∑ j ∈ range (2*n+1), P j v * P (2*n-j) v) =
    ((walkSums f (2*n) (0,0)).map (fun a => (a.choose 1 : ℚ))).sum := by
  obtain ⟨V,W,obs,hz,hs,h₀,hm⟩ := counts f
  have hw : ∀ j v, W j 0 v = P j v := by
    intro j
    induction j with
    | zero => intro v; simp [hz,P0]
    | succ j ih =>
      have hV : V j 0 = P j := funext fun v => (h₀ _ _).trans (ih _)
      intro v
      rw [hs,hV,Ps]
  let B := Iic ((2*n,2*n) : Vertex) ∪ S
  have hb : ∀ v : Vertex, v.1+v.2 ≤ 2*n → v ∈ B :=
    fun _ h => mem_union_left _ (inside h)
  have h := gram hz hs h₀ hm (2*n) 0 0 B hb
  rw [obs] at h
  simp only [hw,← sum_filter] at h
  rw [← h, sum_comm (s := range (2*n+1))]
  apply sum_subset
  · intro v hv
    exact mem_filter.mpr ⟨mem_union_right _ hv, ((mem v).mp hv).2⟩
  · intro v hv hnot
    have hh : n < v.1+v.2 := by
      by_contra! he
      exact hnot ((mem _).mpr ⟨he.trans hn,(mem_filter.mp hv).2⟩)
    exact conv_zero P Po n v hh

theorem mirror (P : ℕ → Vertex → ℚ) (P0 : ∀ v, P 0 v = if v=(0,0) then 1 else 0)
    (Ps : ∀ n v, P (n+1) v = ((neighbors v).map (P n)).sum) :
    ∀ (n : ℕ) (v : Vertex), P n (v.2,v.1) = P n v := by
  intro n
  induction n with
  | zero =>
    rintro ⟨a,b⟩
    simp [P0, and_comm]
  | succ n ih =>
    have h (i j : ℕ) : P n (j,i) = P n (i,j) := ih (i,j)
    rintro ⟨a,b⟩
    rw [Ps,Ps]
    simp only [neighbors,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero]
    split_ifs <;> simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] <;>
      rw [h a (b+1),h (a+1) b] <;>
      try rw [h a (b-1)]
    all_goals try rw [h (a-1) b]
    all_goals ring

end GridID

namespace GridID
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

theorem comparePoint (P : ℕ → Vertex → ℚ) (P0 : ∀ v, P 0 v = if v=(0,0) then 1 else 0)
    (Ps : ∀ n v, P (n+1) v = ((neighbors v).map (P n)).sum)
    (Po : ∀ n (v : Vertex), n < v.1+v.2 ∨ n%2 ≠ (v.1+v.2)%2 → P n v = 0)
    (Pp : ∀ v : Vertex, 0 < P (v.1+v.2) v)
    (C : ℕ → Vertex → ℚ)
    (diag : ∀ v : Vertex, C (v.1+v.2) v = P (v.1+v.2) v ^ 2)
    (nxt : ∀ v : Vertex, C (v.1+v.2+1) v = 2 * P (v.1+v.2) v * P (v.1+v.2+2) v)
    (p v : Vertex) (h : v.1+v.2 = p.1+p.2)
    (le : C (p.1+p.2) v ≤ C (p.1+p.2) p) :
    v = p ∨ v = (p.2,p.1) ∨
      C (p.1+p.2+1) p * C (p.1+p.2) v < C (p.1+p.2+1) v * C (p.1+p.2) p := by
  have hd := diag v
  have hn := nxt v
  rw [h] at hd hn
  rw [hd, diag] at le
  have hv : 0 < P (p.1+p.2) v := h ▸ Pp v
  have hp := Pp p
  have hw : P (v.1+v.2) v ≤ P (p.1+p.2) p := by
    rw [h]
    nlinarith
  rw [geoCount P P0 Ps Po v, geoCount P P0 Ps Po p] at hw
  rcases ratio_compare v p h (by exact_mod_cast hw) with e|e|lt
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  right; right
  have low : P (p.1+p.2) v * P (p.1+p.2+2) p < P (p.1+p.2) p * P (p.1+p.2+2) v := by
    have hh := nextCount P P0 Ps Po v
    have he := geoCount P P0 Ps Po v
    rw [← hh, ← he, ← nextCount P P0 Ps Po p, ← geoCount P P0 Ps Po p, h] at lt
    exact lt
  rw [nxt p, hd, hn, diag p]
  linear_combination 2 * P (p.1+p.2) p * P (p.1+p.2) v * low

end GridID

namespace GridID
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

/-- Use the initial two coefficients to identify a nearest vertex up to
reflection. Its full contribution can then be cancelled from all moments. -/
lemma sparse_sum (C : ℕ → Vertex → ℚ)
    (pos : ∀ (n : ℕ) (v : Vertex), 0 ≤ C n v)
    (early : ∀ (n : ℕ) (v : Vertex), n < v.1+v.2 → C n v = 0)
    (start : ∀ v : Vertex, 0 < C (v.1+v.2) v)
    (symm : ∀ (n : ℕ) (v : Vertex), C n (v.2,v.1) = C n v)
    (cmp : ∀ p v : Vertex, v.1+v.2 = p.1+p.2 →
      C (p.1+p.2) v ≤ C (p.1+p.2) p →
      v = p ∨ v = (p.2,p.1) ∨
        C (p.1+p.2+1) p * C (p.1+p.2) v < C (p.1+p.2+1) v * C (p.1+p.2) p)
    (S T : Finset Vertex)
    (sep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      u.1+u.2+1 < v.1+v.2 ∨ v.1+v.2+1 < u.1+u.2)
    (same : ∀ n, ∑ v ∈ S, C n v = ∑ v ∈ T, C n v)
    (F : Vertex → ℕ) (hF : ∀ v : Vertex, F (v.2,v.1) = F v) :
    ∑ v ∈ S, F v = ∑ v ∈ T, F v := by
  classical
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e | hs
    · rw [e] at same ⊢
      have ht : T = ∅ := by
        by_contra h
        obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr h
        have hle : C (v.1+v.2) v ≤ ∑ u ∈ T, C (v.1+v.2) u :=
          single_le_sum (fun u _ => pos _ u) hv
        rw [← same, sum_empty] at hle
        exact (start v).not_ge hle
      rw [ht]
    obtain ⟨p,hp,hmin⟩ := S.exists_min_image (fun v => v.1+v.2) hs
    let R := p.1+p.2+1
    let U := T.filter fun v => v.1+v.2 ≤ R
    have short (n : ℕ) (hn : n ≤ R) : ∑ v ∈ U, C n v = C n p := by
      have hcut : ∑ v ∈ U, C n v = ∑ v ∈ T, C n v := by
        refine sum_subset (filter_subset _ _) ?_
        intro v hv hnot
        apply early
        exact hn.trans_lt (lt_of_not_ge fun h => hnot (mem_filter.mpr ⟨hv,h⟩))
      rw [hcut, ← same]
      refine sum_eq_single p ?_ (fun h => (h hp).elim)
      intro v hv hne
      have hl : p.1+p.2 ≤ v.1+v.2 := hmin v hv
      have hh := sep p hp v hv hne.symm
      apply early
      unfold R at hn
      omega
    have cut := identify C pos early start symm U p R le_rfl
      (fun _ h => (mem_filter.mp h).2) short (cmp p)
    obtain ⟨q,hq,matchq,mf⟩ :
        ∃ q ∈ T, (∀ n, C n q = C n p) ∧ F q = F p := by
      have inc : U ⊆ T := filter_subset _ _
      rcases cut with e | e
      · exact ⟨p,inc (by rw [e]; exact mem_singleton_self _),fun _ => rfl,rfl⟩
      · exact ⟨(p.2,p.1),inc (by rw [e]; exact mem_singleton_self _),fun n => symm n p,hF p⟩
    have rest (n : ℕ) : ∑ v ∈ S.erase p, C n v = ∑ v ∈ T.erase q, C n v := by
      apply add_right_cancel (b := C n q)
      rw [sum_erase_add T _ hq, matchq, sum_erase_add S _ hp, same]
    have he := ih (S.erase p) (erase_ssubset hp) (T.erase q)
      (fun u hu v hv => sep u (mem_erase.mp hu).2 v (mem_erase.mp hv).2) rest
    rw [← sum_erase_add S F hp, ← sum_erase_add T F hq, he, mf]

/-- First moments determine the number of marks in every reflected pair
when the occupied radii in one coloring are separated by at least two. -/
theorem sparse (f g : Vertex → Bool) (S T : Finset Vertex)
    (fs : ∀ v, f v = true ↔ v ∈ S) (gt : ∀ v, g v = true ↔ v ∈ T)
    (sep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      u.1+u.2+1 < v.1+v.2 ∨ v.1+v.2+1 < u.1+u.2)
    (obs : ∀ n, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) :
    ∀ v : Vertex, (f v).toNat + (f (v.2,v.1)).toNat =
      (g v).toNat + (g (v.2,v.1)).toNat := by
  classical
  obtain ⟨V,W,_,hz,hs,h₀,hm⟩ := counts f
  let P := fun n v => W n 0 v
  have P0 : ∀ v, P 0 v = if v=(0,0) then 1 else 0 := by
    intro v
    simp [P,hz]
  have Ps : ∀ n v, P (n+1) v = ((neighbors v).map (P n)).sum := by
    intro n v
    exact (hs n 0 v).trans (by rw [show V n 0 = P n from funext (h₀ n)])
  have Po : ∀ n (v : Vertex), n < v.1+v.2 ∨ n%2 ≠ (v.1+v.2)%2 → P n v = 0 :=
    fun n v h => (outside hz hs h₀ hm n 0 v h).1
  have Pp : ∀ v : Vertex, 0 < P (v.1+v.2) v := geodesic hz hs h₀ hm
  have pos (n : ℕ) (v : Vertex) : 0 ≤ P n v := (nonneg hz hs h₀ hm n 0 v).1
  let C := fun n v => ∑ j ∈ range (2*n+1), P j v * P (2*n-j) v
  have cp (n : ℕ) (v : Vertex) : 0 ≤ C n v :=
    sum_nonneg (fun _ _ => mul_nonneg (pos _ _) (pos _ _))
  have cb (v : Vertex) : 0 < C (v.1+v.2) v := by
    unfold C
    rw [conv_diag P Po]
    exact pow_pos (Pp v) _
  have cm (n : ℕ) (v : Vertex) : C n (v.2,v.1) = C n v := by
    unfold C
    exact sum_congr rfl fun j _ => congrArg₂ (· * ·)
      (mirror P P0 Ps j v) (mirror P P0 Ps (2*n-j) v)
  have eq (n : ℕ) : ∑ v ∈ S, C n v = ∑ v ∈ T, C n v := by
    let R := n + (S ∪ T).sup (fun v => v.1+v.2)
    have hn : n ≤ R := Nat.le_add_right _ _
    have hR (v : Vertex) (h : v ∈ S ∪ T) : v.1+v.2 ≤ R :=
      (le_sup (f := fun w : Vertex => w.1+w.2) h).trans (Nat.le_add_left _ _)
    have hS (v : Vertex) : v ∈ S ↔ v.1+v.2 ≤ R ∧ f v = true := by
      rw [fs]
      exact ⟨fun h => ⟨hR v (mem_union_left _ h),h⟩, And.right⟩
    have hT (v : Vertex) : v ∈ T ↔ v.1+v.2 ≤ R ∧ g v = true := by
      rw [gt]
      exact ⟨fun h => ⟨hR v (mem_union_right _ h),h⟩, And.right⟩
    have hf := moments f S R hS P P0 Ps Po n hn
    rw [obs] at hf
    exact hf.trans (moments g T R hT P P0 Ps Po n hn).symm
  intro v
  let F := fun u : Vertex =>
    (if u=v then 1 else 0 : ℕ) + (if u=(v.2,v.1) then 1 else 0 : ℕ)
  have hF (u : Vertex) : F (u.2,u.1) = F u := by
    simp only [F, Prod.ext_iff, and_comm, add_comm]
  have h := sparse_sum C cp (conv_zero P Po) cb cm
    (comparePoint P P0 Ps Po Pp C (conv_diag P Po) (conv_next P Po)) S T sep eq F hF
  have toNat (b : Bool) : b.toNat = if b = true then 1 else 0 := by cases b <;> rfl
  simpa [F, sum_add_distrib, toNat, fs, gt] using h

end GridID

namespace HalfPlane
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

lemma half_sum_skew (U : Vertex → ℚ) (h : ∀ v : Vertex, U (v.2, v.1) = -U v)
    (v : Vertex) :
    ((neighbors (v.2,v.1)).map U).sum = -((neighbors v).map U).sum := by
  obtain ⟨x,y⟩ := v
  have hs (a b : ℕ) : U (b,a) = -U (a,b) := h (a,b)
  simp only [neighbors]
  split_ifs <;> simp <;>
    linarith [hs (x+1) y, hs x (y+1), hs (x-1) y, hs x (y-1)]

lemma half_weak {u v : Vertex} (hv : v.2 < v.1) (hu : u ∈ neighbors v) :
    u.2 ≤ u.1 := by
  obtain ⟨a,b⟩ := u
  obtain ⟨x,y⟩ := v
  simp only [neighbors] at hu
  split_ifs at hu <;> simp at hu <;> dsimp only at hv ⊢ <;> omega

lemma half_neighbors (U : Vertex → ℚ) (skew : ∀ v : Vertex, U (v.2,v.1) = -U v)
    (pos : ∀ v : Vertex, v.2 < v.1 → U v ≥ 0)
    {v : Vertex} (hv : v.2 < v.1) (u : Vertex) (hu : u ∈ (neighbors v).toFinset) :
    0 ≤ U u := by
  rcases (half_weak hv (List.mem_toFinset.mp hu)).eq_or_lt with eq | lt
  · have h := skew u
    rw [show (u.2, u.1) = u from Prod.ext eq eq.symm] at h
    linarith
  · exact pos u lt

/-- Every strict vertex connects to (1,0) by decreasing its coordinates. -/
lemma half_connected (P : Vertex → Prop)
    (move : ∀ v w : Vertex, v.2 < v.1 → w.2 < w.1 → v ∈ neighbors w → P v → P w)
    (v : Vertex) (hv : v.2 < v.1) : P v ↔ P (1,0) := by
  have join (s t : Vertex) (hs : s.2 < s.1) (ht : t.2 < t.1) (h : s ∈ neighbors t) :
      P s ↔ P t :=
    ⟨move s t hs ht h, move t s ht hs ((OMA.R_mo_462058_R2.flip s t).mp h)⟩
  obtain ⟨x,y⟩ := v
  change y < x at hv
  induction y with
  | zero =>
    induction x,hv using Nat.le_induction with
    | base => exact Iff.rfl
    | succ x hx ih =>
      exact (join (x+1,0) (x,0) (Nat.zero_lt_succ _) hx (by simp [neighbors])).trans ih
  | succ y ih =>
    exact (join (x,y+1) (x,y) hv (show y < x by omega) (by simp [neighbors])).trans
      (ih (by omega))

section
variable (R F : ℕ → Vertex → ℚ) (R0 : ∀ v, R 0 v = 0)
    (Rs : ∀ n v, R (n+1) v = ((neighbors v).map (R n)).sum + F (n+1) v)
    (Fpos : ∀ n (v : Vertex), v.2 < v.1 → F n v ≥ 0)
    (Fskew : ∀ n (v : Vertex), F n (v.2,v.1) = -F n v)

include R0 Rs Fskew in
lemma half_skew (n : ℕ) (v : Vertex) : R n (v.2,v.1) = -R n v := by
  induction n generalizing v with
  | zero => simp [R0]
  | succ n ih =>
    rw [Rs, Rs n v, half_sum_skew (R n) ih, Fskew]
    ring

include R0 Rs Fpos Fskew

lemma half_nonneg (n : ℕ) (v : Vertex) (hv : v.2 < v.1) : R n v ≥ 0 := by
  induction n generalizing v with
  | zero => rw [R0]
  | succ n ih =>
    rw [Rs, ← List.sum_toFinset _ (once _)]
    exact add_nonneg (Finset.sum_nonneg
      (half_neighbors (R n) (half_skew R F R0 Rs Fskew n) ih hv)) (Fpos _ v hv)

lemma half_spread (n : ℕ) (v w : Vertex) (hv : v.2 < v.1) (hw : w.2 < w.1)
    (hpos : 0 < R n v) : ∃ m ≥ n, 0 < R m w := by
  let P (s : Vertex) := ∃ m ≥ n, 0 < R m s
  have move : ∀ s t : Vertex, s.2 < s.1 → t.2 < t.1 → s ∈ neighbors t → P s → P t := by
    rintro s t _ ht edge ⟨m,hm,hp⟩
    refine ⟨m+1, by omega, ?_⟩
    rw [Rs, ← List.sum_toFinset _ (once _)]
    apply add_pos_of_pos_of_nonneg _ (Fpos _ t ht)
    apply hp.trans_le
    exact Finset.single_le_sum (f := R m)
      (half_neighbors (R m) (half_skew R F R0 Rs Fskew m)
        (half_nonneg R F R0 Rs Fpos Fskew m) ht) (List.mem_toFinset.mpr edge)
  exact (half_connected P move w hw).mpr
    ((half_connected P move v hv).mp ⟨n, le_rfl, hpos⟩)

end
end HalfPlane

namespace HalfPlane
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

section
variable {f g : Vertex → Bool}
    (agree : ∀ v : Vertex, (f v).toNat + (f (v.2,v.1)).toNat =
      (g v).toNat + (g (v.2,v.1)).toNat)
    (side : ∀ v : Vertex, v.2 < v.1 → f (v.2,v.1) = true → f v = true)

include agree in
theorem diag_eq (v : Vertex) (h : v.2 = v.1) : f v = g v := by
  obtain ⟨a,b⟩ := v
  change b = a at h
  subst b
  have hc := agree (a,a)
  simp only at hc
  cases h : f (a,a) <;> cases i : g (a,a) <;> simp_all

include agree side in
theorem right_le (v : Vertex) (h : v.2 < v.1) (hg : g v = true) : f v = true := by
  have he := agree v
  have hs := side v h
  cases a : f v <;> cases b : f (v.2,v.1) <;> cases c : g (v.2,v.1) <;>
    simp_all

include agree in
theorem folded_sub (v : Vertex) (x : ℚ) :
    (if f (v.2,v.1) then x else 0) - (if g (v.2,v.1) then x else 0) =
      -((if f v then x else 0) - (if g v then x else 0)) := by
  have he := agree v
  cases a : f v <;> cases b : f (v.2,v.1) <;> cases c : g v <;>
    cases d : g (v.2,v.1) <;> simp_all

include agree in
theorem match_on_right (eq : ∀ v : Vertex, v.2 < v.1 → f v = g v) : f = g := by
  funext v
  rcases lt_trichotomy v.2 v.1 with h|h|h
  · exact eq v h
  · exact diag_eq agree v h
  have hl : f (v.2,v.1) = g (v.2,v.1) := eq (v.2,v.1) h
  have he := agree v
  rw [hl] at he
  have hc := Nat.add_right_cancel he
  cases a : f v <;> cases b : g v <;> simp_all
end

theorem reflect_sum (A : Vertex → ℚ) (v : Vertex) :
    ((neighbors (v.2,v.1)).map A).sum =
      ((neighbors v).map (fun w => A (w.2,w.1))).sum := by
  obtain ⟨a,b⟩ := v
  simp only [neighbors,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero]
  split_ifs <;> simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] <;> ring

theorem diff_sum (A B : Vertex → ℚ) (l : List Vertex) :
    (l.map A).sum - (l.map B).sum = (l.map (fun w => A w - B w)).sum := by
  induction l with
  | nil => simp
  | cons v l ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

end HalfPlane

namespace HalfPlane
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset
theorem influence (f g : Vertex → Bool)
    (agree : ∀ v : Vertex, (f v).toNat + (f (v.2,v.1)).toNat =
      (g v).toNat + (g (v.2,v.1)).toNat)
    (side : ∀ v : Vertex, v.2 < v.1 → f (v.2,v.1) = true → f v = true)
    (P X Y : ℕ → Vertex → ℚ)
    (pp : ∀ v : Vertex, 0 < P (v.1+v.2) v)
    (pn : ∀ n v, 0 ≤ P n v)
    (pt : ∀ n (v : Vertex), P n (v.2,v.1) = P n v)
    (z : ∀ v, X 0 v = Y 0 v)
    (sx : ∀ n v, X (n+1) v = ((neighbors v).map (X n)).sum +
      if f v then P (n+1) v else 0)
    (sy : ∀ n v, Y (n+1) v = ((neighbors v).map (Y n)).sum +
      if g v then P (n+1) v else 0) :
    (∀ n (v : Vertex), X n (v.2,v.1) - Y n (v.2,v.1) = -(X n v - Y n v)) ∧
    (∀ n (v : Vertex), v.2 < v.1 → Y n v ≤ X n v) ∧
    (f ≠ g → ∀ w : Vertex, w.2 < w.1 → ∃ n, Y n w < X n w) := by
  let R := fun n v => X n v - Y n v
  let F := fun n v => (if f v then P n v else 0) - (if g v then P n v else 0)
  have R0 : ∀ v, R 0 v = 0 := fun v => sub_eq_zero.mpr (z v)
  have Rs : ∀ n v, R (n+1) v = ((neighbors v).map (R n)).sum + F (n+1) v := by
    intro n v
    unfold R F
    rw [sx,sy,← diff_sum]
    ring
  have Fpos : ∀ n (v : Vertex), v.2 < v.1 → F n v ≥ 0 := by
    intro n v hv
    apply sub_nonneg.mpr
    by_cases h : g v = true
    · simp [h,right_le agree side v hv h]
    simp [h]
    split <;> simp [pn]
  have Fskew : ∀ n (v : Vertex), F n (v.2,v.1) = -F n v := by
    intro n v
    unfold F
    rw [pt]
    exact folded_sub agree _ _
  have rs := half_skew R F R0 Rs Fskew
  have rn := half_nonneg R F R0 Rs Fpos Fskew
  refine ⟨rs, fun n v h => sub_nonneg.mp (rn n v h), ?_⟩
  intro hne w hw
  have hn : ¬∀ v : Vertex, v.2 < v.1 → f v = g v :=
    fun h => hne (match_on_right agree h)
  push Not at hn
  obtain ⟨v,hv,he⟩ := hn
  have hgg : g v ≠ true := fun h => he ((right_le agree side v hv h).trans h.symm)
  have hff : f v = true := by
    cases ha : f v <;> cases hb : g v <;> simp [ha,hb] at he hgg ⊢
  have fh : 0 < F (v.1+v.2) v := by simp [F,hff,hgg,pp]
  have rh : 0 < R (v.1+v.2) v := by
    let k := v.1+v.2-1
    have hk : k+1=v.1+v.2 := by unfold k;omega
    rw [← hk, Rs,← List.sum_toFinset _ (once _)]
    rw [← hk] at fh
    exact add_pos_of_nonneg_of_pos (sum_nonneg
      (half_neighbors (R k) (rs k) (rn k) hv)) fh
  obtain ⟨n,_,h⟩ := half_spread R F R0 Rs Fpos Fskew _ v w hv hw rh
  exact ⟨n,sub_pos.mp h⟩

end HalfPlane

namespace HalfPlane
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset
/-- Compare the two contributions from a reflected pair. In the doubly
occupied case the two differences cancel by antisymmetry. -/
theorem pair_le (f g : Vertex → Bool)
    (agree : ∀ v : Vertex, (f v).toNat + (f (v.2,v.1)).toNat =
      (g v).toNat + (g (v.2,v.1)).toNat)
    (side : ∀ v : Vertex, v.2 < v.1 → f (v.2,v.1) = true → f v = true)
    (X Y : Vertex → ℚ)
    (skew : ∀ v : Vertex, X (v.2,v.1) - Y (v.2,v.1) = -(X v - Y v))
    (lr : ∀ v : Vertex, v.2 < v.1 → Y v ≤ X v)
    (ll : ∀ v : Vertex, v.2 < v.1 → Y (v.2,v.1) ≤ X v)
    (v : Vertex) :
    (if g v then Y v else 0) + (if g (v.2,v.1) then Y (v.2,v.1) else 0) ≤
      (if f v then X v else 0) + (if f (v.2,v.1) then X (v.2,v.1) else 0) := by
  have aux (w : Vertex) (hw : w.2 < w.1) :
      (if g w then Y w else 0) + (if g (w.2,w.1) then Y (w.2,w.1) else 0) ≤
        (if f w then X w else 0) + (if f (w.2,w.1) then X (w.2,w.1) else 0) := by
    have c := agree w
    have s := side w hw
    cases a : f w <;> cases b : f (w.2,w.1) <;> cases d : g w <;>
      cases e : g (w.2,w.1) <;> simp [a,b,d,e] at c s ⊢ <;>
        linarith [skew w,lr w hw,ll w hw]
  rcases lt_trichotomy v.2 v.1 with h|h|h
  · exact aux v h
  · have he : (v.2,v.1) = v := Prod.ext h h.symm
    have k := skew v
    rw [he] at k
    rw [he,diag_eq agree v h,show X v = Y v by linarith]
  · rw [add_comm,add_comm (if f v then X v else 0)]
    exact aux (v.2,v.1) h
theorem energy (f : Vertex → Bool) {V W : ℕ → ℕ → Vertex → ℚ}
    (hz : ∀ i v, W 0 i v = if v=(0,0) ∧ i=0 then 1 else 0)
    (hs : ∀ n i v, W (n+1) i v = ((neighbors v).map (V n i)).sum)
    (h₀ : ∀ n v, V n 0 v = W n 0 v)
    (hm : ∀ n i v, V n (i+1) v = W n (i+1) v + if f v then W n i v else 0)
    (N : ℕ) :
    (∑ j ∈ range (N+1), ∑ v ∈ Iic ((N,N) : Vertex),
      W j 0 v * (if f v then V (N-j) 1 v else 0)) = V N 2 (0,0) + V N 1 (0,0) := by
  have hb : ∀ v : Vertex, v.1+v.2 ≤ N → v ∈ Iic ((N,N) : Vertex) :=
    fun _ h => inside h
  have h₂ := gram hz hs h₀ hm N 0 1 _ hb
  have h₁ := gram hz hs h₀ hm N 0 0 _ hb
  norm_num at h₂ h₁
  rw [← h₂,← h₁,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [hm (N-j) 0 v]
  split <;> ring
end HalfPlane

namespace HalfPlane
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

/-- Symmetric nonnegative weights detect a strict difference between reflected
pair sums, since the weight of each vertex is positive at its own distance. -/
theorem strict_total (P : ℕ → Vertex → ℚ) (pp : ∀ v : Vertex, 0 < P (v.1+v.2) v)
    (pn : ∀ n v, 0 ≤ P n v) (pt : ∀ n (v : Vertex), P n (v.2,v.1) = P n v)
    (A B : ℕ → Vertex → ℚ)
    (eq : ∀ N : ℕ, (∑ j ∈ range (N+1), ∑ v ∈ Iic ((N,N) : Vertex), P j v * A (N-j) v) =
      ∑ j ∈ range (N+1), ∑ v ∈ Iic ((N,N) : Vertex), P j v * B (N-j) v)
    (le : ∀ n (v : Vertex), B n v + B n (v.2,v.1) ≤ A n v + A n (v.2,v.1))
    (n : ℕ) (v : Vertex) (lt : B n v + B n (v.2,v.1) < A n v + A n (v.2,v.1)) : False := by
  let N := n + (v.1 + v.2)
  let S := Iic ((N,N) : Vertex)
  have closed (u : Vertex) (hu : u ∈ S) : (u.2,u.1) ∈ S := by
    have h := mem_Iic.mp hu
    exact mem_Iic.mpr ⟨h.2,h.1⟩
  let total (F : ℕ → Vertex → ℚ) :=
    ∑ j ∈ range (N+1), ∑ u ∈ S, P j u * F (N-j) u
  let paired (F : ℕ → Vertex → ℚ) :=
    ∑ j ∈ range (N+1), ∑ u ∈ S, P j u * (F (N-j) u + F (N-j) (u.2,u.1))
  have twice (F : ℕ → Vertex → ℚ) : paired F = total F + total F := by
    dsimp only [paired, total]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [mul_add, sum_add_distrib]
    congr 1
    exact sum_bij' (fun u _ => (u.2,u.1)) (fun u _ => (u.2,u.1)) closed closed
      (fun _ _ => rfl) (fun _ _ => rfl) (fun u _ => by rw [pt])
  have smaller : paired B < paired A := by
    have point (j : ℕ) (u : Vertex) :
        P j u * (B (N-j) u + B (N-j) (u.2,u.1)) ≤
        P j u * (A (N-j) u + A (N-j) (u.2,u.1)) :=
      mul_le_mul_of_nonneg_left (le _ _) (pn _ _)
    have hj : v.1 + v.2 ∈ range (N+1) := mem_range.mpr (by dsimp [N]; omega)
    have hv : v ∈ S := mem_Iic.mpr ⟨by dsimp [N]; omega, by dsimp [N]; omega⟩
    refine sum_lt_sum (fun j _ => sum_le_sum (fun u _ => point j u))
      ⟨v.1 + v.2, hj, sum_lt_sum (fun u _ => point _ u) ⟨v, hv, ?_⟩⟩
    rw [show N - (v.1 + v.2) = n by dsimp [N]; omega]
    exact mul_lt_mul_of_pos_left lt (pp v)
  have same : total A = total B := eq N
  rw [twice B, twice A, same] at smaller
  exact (lt_irrefl _) smaller

end HalfPlane

namespace HalfPlane
open OMA.S_mo_462058

/-- Reflecting all vertices permutes the walk multiset. -/
theorem obs_swap (f : Vertex → Bool) (n : ℕ) (v : Vertex) :
    walkSums (fun w => f (w.2,w.1)) n v = walkSums f n (v.2,v.1) := by
  induction n generalizing v with
  | zero =>
    rcases v with ⟨a,b⟩
    simp [walkSums, and_comm]
  | succ n ih =>
    rcases v with ⟨a,b⟩
    rw [walkSums, walkSums]
    congr 1
    simp only [neighbors]
    have coe (x : Vertex) (l : List Vertex) :
        ((x :: l) : Multiset Vertex) = x ::ₘ (l : Multiset Vertex) := rfl
    split_ifs <;> simp [ih, coe] <;> ac_rfl

/-- A failure of identification under folded agreement requires
asymmetric pairs oriented in each of the two directions. -/
theorem two_sides
    (right : ∀ f g : Vertex → Bool,
      (∀ v : Vertex, (f v).toNat + (f (v.2,v.1)).toNat =
        (g v).toNat + (g (v.2,v.1)).toNat) →
      (∀ v : Vertex, v.2 < v.1 → f (v.2,v.1) = true → f v = true) →
      (∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) →
      f = g ∨ (∀ v : Vertex, f v = g (v.2,v.1)))
    (f g : Vertex → Bool)
    (agree : ∀ v : Vertex, (f v).toNat + (f (v.2,v.1)).toNat =
      (g v).toNat + (g (v.2,v.1)).toNat)
    (obs : ∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0))
    (ne : ¬(f = g ∨ (∀ v : Vertex, f v = g (v.2,v.1)))) :
    (∃ u : Vertex, u.2 < u.1 ∧ f u = true ∧ f (u.2,u.1) = false) ∧
    (∃ v : Vertex, v.2 < v.1 ∧ f v = false ∧ f (v.2,v.1) = true) := by
  constructor
  · by_contra h
    have h₁ : ∀ v : Vertex, (f (v.2,v.1)).toNat + (f v).toNat =
        (g v).toNat + (g (v.2,v.1)).toNat := by
      intro v
      rw [Nat.add_comm, agree]
    have h₂ : ∀ v : Vertex, v.2 < v.1 → f v = true → f (v.2,v.1) = true := by
      intro v hv hfv
      cases hx : f (v.2,v.1) with
      | false => exact (h ⟨v,hv,hfv,hx⟩).elim
      | true => rfl
    have h₃ : ∀ n : ℕ, walkSums (fun w => f (w.2,w.1)) (2*n) (0,0) =
        walkSums g (2*n) (0,0) := fun n => (obs_swap f (2*n) (0,0)).trans (obs n)
    apply ne
    rcases right (fun w => f (w.2,w.1)) g h₁ h₂ h₃ with e|e
    · exact Or.inr fun v => congrFun e (v.2,v.1)
    · exact Or.inl (funext fun v => e (v.2,v.1))
  · by_contra h
    apply ne
    refine right f g agree ?_ obs
    intro v hv hfv
    cases hx : f v with
    | false => exact (h ⟨v,hv,hx,hfv⟩).elim
    | true => rfl

end HalfPlane

namespace HalfPlane
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset
/-- If f is polarized, the second moment forces g to choose all its
singletons consistently. No finiteness hypothesis on either coloring. -/
theorem polarized (f g : Vertex → Bool)
    (agree : ∀ v : Vertex, (f v).toNat + (f (v.2,v.1)).toNat =
      (g v).toNat + (g (v.2,v.1)).toNat)
    (side : ∀ v : Vertex, v.2 < v.1 → f (v.2,v.1) = true → f v = true)
    (obs : ∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) :
    f = g ∨ (∀ v : Vertex, f v = g (v.2,v.1)) := by
  obtain ⟨V,W,readf,hz,hs,h₀,hm⟩ := counts f
  obtain ⟨U,Z,readg,gz,gs,g₀,gm⟩ := counts g
  let P := fun n v => W n 0 v
  let X := fun n v => V n 1 v
  let Y := fun n v => U n 1 v
  have P0 : ∀ v, P 0 v = if v=(0,0) then 1 else 0 := by
    intro v
    simp [P,hz]
  have Ps : ∀ n v, P (n+1) v = ((neighbors v).map (P n)).sum := by
    intro n v
    exact (hs n 0 v).trans (by rw [show V n 0 = P n from funext (h₀ n)])
  have pp := geodesic hz hs h₀ hm
  have pn : ∀ n v, 0 ≤ P n v := fun n v => (nonneg hz hs h₀ hm n 0 v).1
  have pt := GridID.mirror P P0 Ps
  have hw : ∀ j v, Z j 0 v = P j v := by
    intro j
    induction j with
    | zero => intro v; simp [gz,P0]
    | succ j ih =>
      have hU : U j 0 = P j := funext fun v => (g₀ _ _).trans (ih _)
      intro v
      rw [gs,hU,Ps]
  have xs (n : ℕ) (v : Vertex) : X (n+1) v = ((neighbors v).map (X n)).sum +
      if f v then P (n+1) v else 0 := by
    unfold X
    rw [hm _ 0,hs _ 1]
  have ys (n : ℕ) (v : Vertex) : Y (n+1) v = ((neighbors v).map (Y n)).sum +
      if g v then P (n+1) v else 0 := by
    unfold Y
    rw [gm _ 0,gs _ 1,hw]
  have z (v : Vertex) : X 0 v = Y 0 v := by
    by_cases h : v = (0,0)
    · subst v
      simp [X,Y,hm,gm,hz,gz,diag_eq agree (0,0) rfl]
    simp [X,Y,hm,gm,hz,gz,h]
  have zt (v : Vertex) : X 0 v = Y 0 (v.2,v.1) := by
    rw [z]
    obtain ⟨a,b⟩ := v
    by_cases h : (a,b) = ((0,0) : Vertex)
    · simp only [Prod.mk.injEq] at h
      rw [h.1,h.2]
    have h' : (b,a) ≠ ((0,0) : Vertex) := by simpa [and_comm] using h
    simp [Y,gm,gz,h,h']
  let t := fun v : Vertex => g (v.2,v.1)
  have agt (v : Vertex) : (f v).toNat + (f (v.2,v.1)).toNat =
      (t v).toNat + (t (v.2,v.1)).toNat := by rw [agree,add_comm]
  have yt (n : ℕ) (v : Vertex) : Y (n+1) (v.2,v.1) =
      ((neighbors v).map (fun w => Y n (w.2,w.1))).sum +
      if t v then P (n+1) v else 0 := by rw [ys,reflect_sum,pt]
  obtain ⟨skew,lr,_⟩ := influence f g agree side P X Y pp pn pt z xs ys
  obtain ⟨_,ll,strict⟩ := influence f t agt side P X (fun n v => Y n (v.2,v.1))
    pp pn pt zt xs yt
  have same (N i : ℕ) : V N i (0,0) = U N i (0,0) := by
    by_cases he : N%2=0
    · obtain ⟨m,rfl⟩ : ∃ m, N = 2*m := ⟨N/2,by omega⟩
      rw [readf,readg,obs]
    rw [(outside hz hs h₀ hm N i (0,0) (Or.inr he)).2,
      (outside gz gs g₀ gm N i (0,0) (Or.inr he)).2]
  let A := fun n v => if f v then X n v else 0
  let B := fun n v => if g v then Y n v else 0
  have eq (N : ℕ) :
      (∑ j ∈ range (N+1), ∑ v ∈ Iic ((N,N) : Vertex), P j v * A (N-j) v) =
        ∑ j ∈ range (N+1), ∑ v ∈ Iic ((N,N) : Vertex), P j v * B (N-j) v := by
    have eg := energy g gz gs g₀ gm N
    simp only [hw] at eg
    exact (energy f hz hs h₀ hm N).trans
      ((congrArg₂ (· + ·) (same N 2) (same N 1)).trans eg.symm)
  have le (n : ℕ) (v : Vertex) : B n v + B n (v.2,v.1) ≤ A n v + A n (v.2,v.1) :=
    pair_le f g agree side (X n) (Y n) (skew n) (lr n) (ll n) v
  by_cases he : f = g
  · exact Or.inl he
  by_cases ht : f = t
  · exact Or.inr (congrFun ht)
  have hn : ¬∀ v : Vertex, v.2 < v.1 → f v = g v :=
    fun h => he (match_on_right agree h)
  push Not at hn
  obtain ⟨v,hv,hne⟩ := hn
  obtain ⟨n,lt⟩ := strict ht v hv
  exfalso
  apply strict_total P pp pn pt A B eq le n v
  have hh := agree v
  have h := side v hv
  cases a : f v <;> cases b : f (v.2,v.1) <;> cases c : g v <;> cases d : g (v.2,v.1) <;>
    simp [a,b,c,d,A,B] at hh h hne ⊢
  exact lt
end HalfPlane

open OMA.S_mo_462058 Finset

/-- Recover the multiplicity of each orbit. Both sets have a repeated
radius or two consecutive occupied radii. -/
def H1 : Prop :=
  ∀ (f g : Vertex → Bool) (S T : Finset Vertex),
    (∀ v, f v = true ↔ v ∈ S) → (∀ v, g v = true ↔ v ∈ T) →
    2 ≤ S.card → S.card ≤ T.card →
    (∀ x : ℕ → Vertex, StrictMono x → ∃ i ≤ S.card, x i ∉ T) →
    (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ p.1+p.2 ≤ q.1+q.2+1 ∧ q.1+q.2 ≤ p.1+p.2+1) →
    (∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ p.1+p.2 ≤ q.1+q.2+1 ∧ q.1+q.2 ≤ p.1+p.2+1) →
    (∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) →
    ∀ v : Vertex, (f v).toNat + (f (v.2,v.1)).toNat =
      (g v).toNat + (g (v.2,v.1)).toNat

/-- Decide orientation once two asymmetric pairs, pointing in opposite
directions, have been aligned. The remaining ambiguity is now trivial
on those two orbits, and the conclusion is literal equality. -/
def H2 : Prop :=
  ∀ f g : Vertex → Bool,
    {v | f v = true}.Finite → {v | g v = true}.Finite →
    (∀ v : Vertex, (f v).toNat + (f (v.2,v.1)).toNat =
      (g v).toNat + (g (v.2,v.1)).toNat) →
    (∃ u : Vertex, u.2 < u.1 ∧ f u = true ∧ f (u.2,u.1) = false ∧ g u = true) →
    (∃ v : Vertex, v.2 < v.1 ∧ f v = false ∧ f (v.2,v.1) = true ∧ g v = false) →
    (∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) →
    f = g

theorem main : H1 → H2 → OMA.R_mo_462058_R2.H2 := by
  intro recover aligned f g S T fs gt cs ct chain obs
  have close (U : Finset Vertex)
      (hn : ¬ (∀ u ∈ U, ∀ v ∈ U, u ≠ v →
        u.1+u.2+1 < v.1+v.2 ∨ v.1+v.2+1 < u.1+u.2)) :
      ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ p.1+p.2 ≤ q.1+q.2+1 ∧ q.1+q.2 ≤ p.1+p.2+1 := by
    push Not at hn
    obtain ⟨p,hp,q,hq,ne,h₁,h₂⟩ := hn
    exact ⟨p,hp,q,hq,ne,h₂,h₁⟩
  have fold : ∀ v : Vertex, (f v).toNat + (f (v.2,v.1)).toNat =
      (g v).toNat + (g (v.2,v.1)).toNat := by
    by_cases hs : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
        u.1+u.2+1 < v.1+v.2 ∨ v.1+v.2+1 < u.1+u.2
    · exact GridID.sparse f g S T fs gt hs obs
    by_cases ht : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
        u.1+u.2+1 < v.1+v.2 ∨ v.1+v.2+1 < u.1+u.2
    · exact fun v => (GridID.sparse g f T S gt fs ht (fun n => (obs n).symm) v).symm
    exact recover f g S T fs gt cs ct chain (close S hs) (close T ht) obs
  by_contra ne
  have rev : ¬(g = f ∨ (∀ v : Vertex, g v = f (v.2,v.1))) := by
    rintro (e|e)
    · exact ne (.inl e.symm)
    exact ne (.inr fun v => (e (v.2,v.1)).symm)
  obtain ⟨⟨p,hp,fp,fp'⟩,⟨q,hq,fq,fq'⟩⟩ :=
    HalfPlane.two_sides HalfPlane.polarized f g fold obs ne
  obtain ⟨⟨r,hr,gr,gr'⟩,⟨s,hs,gs,gs'⟩⟩ :=
    HalfPlane.two_sides HalfPlane.polarized g f (fun v => (fold v).symm)
      (fun n => (obs n).symm) rev
  have ff : {v | f v = true}.Finite := S.finite_toSet.subset fun v h => (fs v).mp h
  have fg : {v | g v = true}.Finite := T.finite_toSet.subset fun v h => (gt v).mp h
  let t := fun v : Vertex => g (v.2,v.1)
  have ft : {v | t v = true}.Finite := (fg.image Prod.swap).subset fun v h =>
    ⟨(v.2,v.1),h,rfl⟩
  have ftc (v : Vertex) : (f v).toNat + (f (v.2,v.1)).toNat =
      (t v).toNat + (t (v.2,v.1)).toNat := by rw [fold,add_comm]
  have ot (n : ℕ) : walkSums f (2*n) (0,0) = walkSums t (2*n) (0,0) :=
    (obs n).trans (HalfPlane.obs_swap g _ (0,0)).symm
  have cp := fold p
  have cq := fold q
  have cr := fold r
  have cs' := fold s
  have ar : ∃ u : Vertex, u.2 < u.1 ∧ f u = true ∧ f (u.2,u.1) = false ∧ g u = true := by
    by_contra h
    have gp : g p ≠ true := fun e => h ⟨p,hp,fp,fp',e⟩
    have gp' : t p = true := by
      unfold t
      cases a : g (p.2,p.1) <;> simp [a,gp,fp,fp'] at cp ⊢
    have fr : f r = false ∧ f (r.2,r.1) = true := by
      cases a : f r <;> cases b : f (r.2,r.1) <;> simp [a,b,gr,gr'] at cr ⊢
      exact h ⟨r,hr,a,b,gr⟩
    exact ne (.inr (congrFun (aligned f t ff ft ftc ⟨p,hp,fp,fp',gp'⟩
      ⟨r,hr,fr.1,fr.2,gr'⟩ ot)))
  have al : ∃ v : Vertex, v.2 < v.1 ∧ f v = false ∧ f (v.2,v.1) = true ∧ g v = false := by
    by_contra h
    have gq : g q ≠ false := fun e => h ⟨q,hq,fq,fq',e⟩
    have gq' : t q = false := by
      unfold t
      cases a : g (q.2,q.1) <;> simp [a,gq,fq,fq'] at cq ⊢
    have fss : f s = true ∧ f (s.2,s.1) = false := by
      cases a : f s <;> cases b : f (s.2,s.1) <;> simp [a,b,gs,gs'] at cs' ⊢
      exact h ⟨s,hs,a,b,gs⟩
    exact ne (.inr (congrFun (aligned f t ff ft ftc ⟨s,hs,fss.1,fss.2,gs'⟩
      ⟨q,hq,fq,fq',gq'⟩ ot)))
  exact ne (.inl (aligned f g ff fg fold ar al obs))

end OMA.R_mo_462058_R2_H2_R1
