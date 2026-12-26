import OMAReductions.R_mo_462058_R2

/-!
# Identifying a singleton by first moments on the quarter-plane

Source: GSofer, https://mathoverflow.net/questions/462058
Formalization by Brean0. The argument uses the Gram identity in the
reduction by a458312 (#362018). See also domotorp's squared-binomial
observation and Timothy Chow's suggestion to study individual layers.

For a point (a,b) at distance d, let P count walks back to the origin.
The first two nonzero coefficients of its contribution to the total
reading are P(d)^2 and 2 P(d) P(d+2). At a fixed d the binomial P(d)
strictly increases towards the diagonal up to reflection, whereas

  P(d+2) / P(d) = (d+1)(d+2)(d+4) / ((a+2)(b+2))

strictly decreases. A sum matching the singleton at the leading
coefficient therefore overshoots the next one unless one contributor
is the singleton or its reflection. Positivity excludes all others.

The argument works on every finite ball. No finiteness or antichain
assumption on the competing configuration is needed.
-/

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

/-- A single occupied vertex is determined up to reflection by just the
first moments. The competing coloring may even have infinite support. -/
theorem singleton_total (f g : Vertex → Bool) (p : Vertex)
    (one : ∀ v, f v = true ↔ v=p)
    (equal : ∀ n : ℕ,
      ((walkSums f (2*n) (0,0)).map (fun a => (a.choose 1 : ℚ))).sum =
      ((walkSums g (2*n) (0,0)).map (fun a => (a.choose 1 : ℚ))).sum) :
    f = g ∨ (∀ v : Vertex, f v = g (v.2,v.1)) := by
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
  let S (R : ℕ) := (Iic ((R,R) : Vertex)).filter fun v => v.1+v.2 ≤ R ∧ g v
  have mem (R : ℕ) (v : Vertex) : v ∈ S R ↔ v.1+v.2 ≤ R ∧ g v = true := by
    unfold S
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨inside h.1,h⟩⟩
  have cut (R : ℕ) (hR : p.1+p.2+1 ≤ R) :
      S R = {p} ∨ S R = {(p.2,p.1)} := by
    have hmem : ∀ v : Vertex, v ∈ ({p} : Finset Vertex) ↔ v.1+v.2 ≤ R ∧ f v = true := by
      intro v
      rw [one,mem_singleton]
      exact ⟨fun h => ⟨by rw [h];omega,h⟩,And.right⟩
    have same : ∀ n ≤ R, ∑ v ∈ S R, C n v = C n p := by
      intro n hn
      have hf := moments f {p} R hmem P P0 Ps Po n hn
      rw [sum_singleton, equal] at hf
      exact (moments g (S R) R (mem R) P P0 Ps Po n hn).trans hf.symm
    exact identify C cp (conv_zero P Po) cb cm (S R) p R hR
      (fun v h => ((mem R v).mp h).1) same
      (comparePoint P P0 Ps Po Pp C (conv_diag P Po) (conv_next P Po) p)
  by_cases h : g p = true
  · left
    funext v
    let R := p.1+p.2+1+v.1+v.2
    have hp : p ∈ S R := (mem R p).mpr ⟨by unfold R;omega,h⟩
    have he : S R = {p} := by
      rcases cut R (by unfold R;omega) with e|e
      · exact e
      rw [e,mem_singleton] at hp
      exact e.trans (congrArg (fun w => ({w} : Finset Vertex)) hp.symm)
    have hv := mem R v
    rw [he,mem_singleton] at hv
    have : v.1+v.2 ≤ R := by unfold R;omega
    exact Bool.eq_iff_iff.mpr ((one v).trans (by simpa [this] using hv))
  right
  intro v
  let R := p.1+p.2+1+v.1+v.2
  have he : S R = {(p.2,p.1)} := by
    rcases cut R (by unfold R;omega) with e|e
    · exact (h (((mem R p).mp (by simp [e])).2)).elim
    exact e
  have hv := mem R (v.2,v.1)
  rw [he,mem_singleton] at hv
  have : v.2+v.1 ≤ R := by unfold R;omega
  apply Bool.eq_iff_iff.mpr
  rw [one]
  simpa [Prod.ext_iff,and_comm,this] using hv

end GridID

theorem OMA.solution : OMA.R_mo_462058_R2.H1 := by
  intro f g p one _ _ equal
  exact GridID.singleton_total f g p one fun n => by rw [equal]
