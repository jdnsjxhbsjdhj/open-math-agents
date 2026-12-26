import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped BigOperators Classical

namespace OMA.H2_Full

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev GraphReal (m : ℕ) (G : SimpleGraph (Fin m)) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ u v : Fin m, (u = v ∨ G.Adj u v) ∧ ∀ w, x w ≠ 0 → w = u ∨ w = v}

private noncomputable abbrev affineGraphMap {m : ℕ} {G : SimpleGraph (Fin m)}
    (p : Fin m → E2) (x : GraphReal m G) : E2 :=
  ∑ v : Fin m, x.1 v • p v

private noncomputable abbrev polyline {k : ℕ} (q : Fin (k + 2) → E2)
    (t : Set.Icc (0 : ℝ) 1) : E2 :=
  let s : ℝ := t.1 * ((k + 1 : ℕ) : ℝ)
  let j : ℕ := min k ⌊s⌋₊
  let r : ℝ := s - (j : ℝ)
  (1 - r) • q ⟨j, by omega⟩ + r • q ⟨j + 1, by omega⟩

private abbrev cross (a b c : E2) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private abbrev openSeg (a b : E2) : Set E2 :=
  {q : E2 | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ q = (1 - t) • a + t • b}

private abbrev triClosed (a b c : E2) : Set E2 :=
  {q : E2 | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
    q = α • a + β • b + γ • c}

private abbrev IsGoodEdgeSet {n : ℕ} (p : Fin n → E2) (E : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ E, e.card = 2) ∧
  (∀ u v : Fin n, ({u, v} : Finset (Fin n)) ∈ E →
    ∀ w : Fin n, w ≠ u → w ≠ v → p w ∉ openSeg (p u) (p v)) ∧
  (∀ u₁ v₁ u₂ v₂ : Fin n,
    ({u₁, v₁} : Finset (Fin n)) ∈ E → ({u₂, v₂} : Finset (Fin n)) ∈ E →
    ({u₁, v₁} : Finset (Fin n)) ≠ {u₂, v₂} →
    Disjoint (openSeg (p u₁) (p v₁)) (openSeg (p u₂) (p v₂)))

private abbrev topBdry {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + (i.val - 1), by omega⟩

private abbrev botBdry {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + k' + (i.val - 1), by omega⟩

private abbrev polyVert {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + 2 * k' + extra + (i.val - 1), by omega⟩

private abbrev IsEmptyTri {n : ℕ} (p : Fin n → E2) (E : Finset (Finset (Fin n))) (a b c : Fin n) : Prop :=
  ({a, b} : Finset (Fin n)) ∈ E ∧ ({b, c} : Finset (Fin n)) ∈ E ∧ ({c, a} : Finset (Fin n)) ∈ E ∧
  0 < cross (p a) (p b) (p c) ∧
  ∀ w : Fin n, w ∉ ({a, b, c} : Finset (Fin n)) → p w ∉ triClosed (p a) (p b) (p c)

/-! Section 1: Elementary 2D Geometry & Linear Separation -/

private lemma e2_ext {a b : E2} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private noncomputable def mkE2 (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

private noncomputable def rot90 (v : E2) : E2 := mkE2 (-v 1) (v 0)

private def dot2 (a b : E2) : ℝ := a 0 * b 0 + a 1 * b 1

private lemma norm_sq_E2 (v : E2) : ‖v‖ ^ 2 = dot2 v v := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  unfold dot2
  simp [Real.norm_eq_abs, sq]

private lemma lagrange_2d (a b : E2) :
    (dot2 a b) ^ 2 + (cross 0 a b) ^ 2 = dot2 a a * dot2 b b := by
  unfold dot2 cross
  simp only [PiLp.zero_apply, sub_zero]
  ring

private lemma cross_rot90 (a b : E2) : cross 0 a (rot90 b) = dot2 a b := by
  unfold cross rot90 dot2 mkE2
  simp only [PiLp.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma cross_zero_add_right (a b c : E2) :
    cross 0 a (b + c) = cross 0 a b + cross 0 a c := by
  unfold cross; simp only [PiLp.zero_apply, PiLp.add_apply, sub_zero]; ring

private lemma cross_zero_sub_right (a b c : E2) :
    cross 0 a (b - c) = cross 0 a b - cross 0 a c := by
  unfold cross; simp only [PiLp.zero_apply, PiLp.sub_apply, sub_zero]; ring

private lemma cross_zero_smul_right (r : ℝ) (a b : E2) :
    cross 0 a (r • b) = r * cross 0 a b := by
  unfold cross; simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, sub_zero]; ring

private lemma cross_zero_smul_left (r : ℝ) (a b : E2) :
    cross 0 (r • a) b = r * cross 0 a b := by
  unfold cross; simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, sub_zero]; ring

private lemma cross_zero_neg_left (a b : E2) : cross 0 (-a) b = -cross 0 a b := by
  unfold cross; simp only [PiLp.zero_apply, PiLp.neg_apply, sub_zero]; ring

private lemma cross_zero_neg_right (a b : E2) : cross 0 a (-b) = -cross 0 a b := by
  unfold cross; simp only [PiLp.zero_apply, PiLp.neg_apply, sub_zero]; ring

private lemma cross_zero_swap (a b : E2) : cross 0 a b = -cross 0 b a := by
  unfold cross; simp only [PiLp.zero_apply, sub_zero]; ring

private lemma cross_zero_self (a : E2) : cross 0 a a = 0 := by
  unfold cross; simp only [PiLp.zero_apply, sub_zero]; ring

private lemma cross_zero_right (a : E2) : cross 0 a 0 = 0 := by
  unfold cross; simp only [PiLp.zero_apply, sub_zero]; ring

private lemma cross_eq_zero_sub (a b c : E2) : cross a b c = cross 0 (b - a) (c - a) := by
  unfold cross; simp only [PiLp.zero_apply, PiLp.sub_apply, sub_zero]

private lemma cross_swap23 (a b c : E2) : cross a b c = -cross a c b := by unfold cross; ring
private lemma cross_cyclic (a b c : E2) : cross a b c = cross b c a := by unfold cross; ring

private lemma cross_abs_le_mul_norm (a b : E2) : |cross 0 a b| ≤ ‖a‖ * ‖b‖ := by
  have h1 : (cross 0 a b) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, norm_sq_E2, norm_sq_E2, ← lagrange_2d a b]
    nlinarith [sq_nonneg (dot2 a b)]
  have h2 : 0 ≤ ‖a‖ * ‖b‖ := mul_nonneg (norm_nonneg a) (norm_nonneg b)
  nlinarith [sq_abs (cross 0 a b), abs_nonneg (cross 0 a b)]

private lemma dot2_abs_le_mul_norm (a b : E2) : |dot2 a b| ≤ ‖a‖ * ‖b‖ := by
  have h1 : (dot2 a b) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, norm_sq_E2, norm_sq_E2, ← lagrange_2d a b]
    nlinarith [sq_nonneg (cross 0 a b)]
  have h2 : 0 ≤ ‖a‖ * ‖b‖ := mul_nonneg (norm_nonneg a) (norm_nonneg b)
  nlinarith [sq_abs (dot2 a b), abs_nonneg (dot2 a b)]

private lemma dot2_comm (a b : E2) : dot2 a b = dot2 b a := by unfold dot2; ring
private lemma dot2_add_right (a b c : E2) : dot2 a (b + c) = dot2 a b + dot2 a c := by
  unfold dot2; simp only [PiLp.add_apply]; ring
private lemma dot2_sub_right (a b c : E2) : dot2 a (b - c) = dot2 a b - dot2 a c := by
  unfold dot2; simp only [PiLp.sub_apply]; ring
private lemma dot2_smul_right (r : ℝ) (a b : E2) : dot2 a (r • b) = r * dot2 a b := by
  unfold dot2; simp only [PiLp.smul_apply, smul_eq_mul]; ring
private lemma dot2_neg_left (a b : E2) : dot2 (-a) b = -dot2 a b := by
  unfold dot2; simp only [PiLp.neg_apply]; ring
private lemma dot2_neg_right (a b : E2) : dot2 a (-b) = -dot2 a b := by
  unfold dot2; simp only [PiLp.neg_apply]; ring

private lemma dot2_self_eq_zero {a : E2} (h : dot2 a a = 0) : a = 0 := by
  have hnorm : ‖a‖ ^ 2 = 0 := by rw [norm_sq_E2, h]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

private lemma dot2_unit_add_pos {u v : E2} (hu : dot2 u u = 1) (hv : dot2 v v = 1)
    (hne : u ≠ -v) : 0 < 1 + dot2 u v := by
  have hnonneg : 0 ≤ dot2 (u + v) (u + v) := by rw [← norm_sq_E2]; exact sq_nonneg _
  have hcalc : dot2 (u + v) (u + v) = 2 * (1 + dot2 u v) := by
    unfold dot2 at hu hv ⊢; simp only [PiLp.add_apply]; linarith
  have hne0 : dot2 (u + v) (u + v) ≠ 0 := fun h0 => hne (eq_neg_of_add_eq_zero_left (dot2_self_eq_zero h0))
  linarith [lt_of_le_of_ne hnonneg (Ne.symm hne0)]

private lemma unit_eq_of_dot2_pos_cross_zero {u v : E2} (hu : dot2 u u = 1) (hv : dot2 v v = 1)
    (hdot : 0 < dot2 u v) (hcr : cross 0 u v = 0) : u = v := by
  have hlag := lagrange_2d u v
  rw [hu, hv, hcr] at hlag
  have hd1 : dot2 u v = 1 := by nlinarith
  have hdiff : dot2 (u - v) (u - v) = 0 := by
    unfold dot2 at hu hv hd1 ⊢; simp only [PiLp.sub_apply]; linarith
  exact sub_eq_zero.mp (dot2_self_eq_zero hdiff)

private def closedSeg (a b : E2) : Set E2 :=
  {q : E2 | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ q = (1 - t) • a + t • b}

private lemma isCompact_closedSeg (a b : E2) : IsCompact (closedSeg a b) := by
  have hEq : closedSeg a b = (fun t : ℝ => (1 - t) • a + t • b) '' Set.Icc (0 : ℝ) 1 := by
    ext q; simp only [closedSeg, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨t, h0, h1, rfl⟩; exact ⟨t, ⟨h0, h1⟩, rfl⟩
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨t, h0, h1, rfl⟩
  rw [hEq]
  exact isCompact_Icc.image
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))

private lemma openSeg_subset_closedSeg (a b : E2) : openSeg a b ⊆ closedSeg a b := by
  rintro q ⟨t, h0, h1, rfl⟩; exact ⟨t, le_of_lt h0, le_of_lt h1, rfl⟩

private lemma left_mem_closedSeg (a b : E2) : a ∈ closedSeg a b := ⟨0, le_rfl, zero_le_one, by simp⟩
private lemma right_mem_closedSeg (a b : E2) : b ∈ closedSeg a b := ⟨1, zero_le_one, le_rfl, by simp⟩

private lemma closedSeg_symm (a b : E2) : closedSeg a b = closedSeg b a := by
  ext q; constructor <;>
  · rintro ⟨t, h0, h1, rfl⟩
    exact ⟨1 - t, by linarith, by linarith, by rw [sub_sub_cancel]; abel⟩

private lemma openSeg_symm (a b : E2) : openSeg a b = openSeg b a := by
  ext q; constructor <;>
  · rintro ⟨t, h0, h1, rfl⟩
    exact ⟨1 - t, by linarith, by linarith, by rw [sub_sub_cancel]; abel⟩

private lemma closedSeg_subset_triClosed_12 (a b c : E2) : closedSeg a b ⊆ triClosed a b c := by
  rintro q ⟨t, h0, h1, rfl⟩
  exact ⟨1 - t, t, 0, by linarith, h0, le_rfl, by ring, by simp⟩

private lemma closedSeg_subset_triClosed_23 (a b c : E2) : closedSeg b c ⊆ triClosed a b c := by
  rintro q ⟨t, h0, h1, rfl⟩
  exact ⟨0, 1 - t, t, le_rfl, by linarith, h0, by ring, by simp⟩

private lemma closedSeg_subset_triClosed_31 (a b c : E2) : closedSeg c a ⊆ triClosed a b c := by
  rintro q ⟨t, h0, h1, rfl⟩
  exact ⟨t, 0, 1 - t, h0, le_rfl, by linarith, by ring, by simp [add_comm]⟩

private lemma closedSeg_convex_comb {a b x y z : E2} {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1)
    (hx : x ∈ closedSeg a b) (hy : y ∈ closedSeg a b) (hz : z ∈ closedSeg a b) :
    α • x + β • y + γ • z ∈ closedSeg a b := by
  rcases hx with ⟨tx, htx0, htx1, rfl⟩
  rcases hy with ⟨ty, hty0, hty1, rfl⟩
  rcases hz with ⟨tz, htz0, htz1, rfl⟩
  refine ⟨α * tx + β * ty + γ * tz, by nlinarith, by nlinarith, ?_⟩
  apply e2_ext <;>
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have : 1 - (α * tx + β * ty + γ * tz) = α * (1 - tx) + β * (1 - ty) + γ * (1 - tz) := by linarith
    rw [this]; ring

private lemma triClosed_dist_to_closedSeg {s₀ s₁ a b c z : E2} {r : ℝ}
    (hz : z ∈ triClosed a b c)
    (ha : ∃ a' ∈ closedSeg s₀ s₁, ‖a - a'‖ ≤ r)
    (hb : ∃ b' ∈ closedSeg s₀ s₁, ‖b - b'‖ ≤ r)
    (hc : ∃ c' ∈ closedSeg s₀ s₁, ‖c - c'‖ ≤ r) :
    ∃ z' ∈ closedSeg s₀ s₁, ‖z - z'‖ ≤ r := by
  rcases hz with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  rcases ha with ⟨a', ha', hra⟩
  rcases hb with ⟨b', hb', hrb⟩
  rcases hc with ⟨c', hc', hrc⟩
  refine ⟨α • a' + β • b' + γ • c', closedSeg_convex_comb hα hβ hγ hsum ha' hb' hc', ?_⟩
  have hdiff : (α • a + β • b + γ • c) - (α • a' + β • b' + γ • c') =
      α • (a - a') + β • (b - b') + γ • (c - c') := by
    simp only [smul_sub]; abel
  rw [hdiff]
  calc ‖α • (a - a') + β • (b - b') + γ • (c - c')‖
      ≤ ‖α • (a - a') + β • (b - b')‖ + ‖γ • (c - c')‖ := norm_add_le _ _
    _ ≤ (‖α • (a - a')‖ + ‖β • (b - b')‖) + ‖γ • (c - c')‖ := by linarith [norm_add_le (α • (a - a')) (β • (b - b'))]
    _ = α * ‖a - a'‖ + β * ‖b - b'‖ + γ * ‖c - c'‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα, abs_of_nonneg hβ, abs_of_nonneg hγ]
    _ ≤ α * r + β * r + γ * r := by nlinarith
    _ = r := by
        have : α * r + β * r + γ * r = (α + β + γ) * r := by ring
        rw [this, hsum, one_mul]

private def affCross (base dir x : E2) : ℝ := cross 0 dir (x - base)

private lemma affCross_affine2 (base dir a b : E2) (t : ℝ) :
    affCross base dir ((1 - t) • a + t • b) =
      (1 - t) * affCross base dir a + t * affCross base dir b := by
  unfold affCross cross
  simp only [PiLp.zero_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub_zero]
  ring

private lemma affCross_affine3 (base dir a b c : E2) {α β γ : ℝ} (hsum : α + β + γ = 1) :
    affCross base dir (α • a + β • b + γ • c) =
      α * affCross base dir a + β * affCross base dir b + γ * affCross base dir c := by
  unfold affCross cross
  simp only [PiLp.zero_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub_zero]
  have h0 : α * a 0 + β * b 0 + γ * c 0 - base 0 =
      α * (a 0 - base 0) + β * (b 0 - base 0) + γ * (c 0 - base 0) := by
    calc α * a 0 + β * b 0 + γ * c 0 - base 0
        = α * a 0 + β * b 0 + γ * c 0 - (α + β + γ) * base 0 := by rw [hsum, one_mul]
      _ = _ := by ring
  have h1 : α * a 1 + β * b 1 + γ * c 1 - base 1 =
      α * (a 1 - base 1) + β * (b 1 - base 1) + γ * (c 1 - base 1) := by
    calc α * a 1 + β * b 1 + γ * c 1 - base 1
        = α * a 1 + β * b 1 + γ * c 1 - (α + β + γ) * base 1 := by rw [hsum, one_mul]
      _ = _ := by ring
  rw [h0, h1]; ring

private lemma affCross_pos_on_openSeg {base dir a b : E2}
    (ha : 0 ≤ affCross base dir a) (hb : 0 ≤ affCross base dir b)
    (hsum : 0 < affCross base dir a + affCross base dir b) :
    ∀ z ∈ openSeg a b, 0 < affCross base dir z := by
  rintro z ⟨t, ht0, ht1, rfl⟩; rw [affCross_affine2]
  by_cases ha0 : 0 < affCross base dir a
  · nlinarith
  · have hb0 : 0 < affCross base dir b := by linarith
    nlinarith

private lemma affCross_neg_on_openSeg {base dir a b : E2}
    (ha : affCross base dir a ≤ 0) (hb : affCross base dir b ≤ 0)
    (hsum : affCross base dir a + affCross base dir b < 0) :
    ∀ z ∈ openSeg a b, affCross base dir z < 0 := by
  rintro z ⟨t, ht0, ht1, rfl⟩; rw [affCross_affine2]
  by_cases ha0 : affCross base dir a < 0
  · nlinarith
  · have hb0 : affCross base dir b < 0 := by linarith
    nlinarith

private lemma affCross_nonneg_on_openSeg {base dir a b : E2}
    (ha : 0 ≤ affCross base dir a) (hb : 0 ≤ affCross base dir b) :
    ∀ z ∈ openSeg a b, 0 ≤ affCross base dir z := by
  rintro z ⟨t, ht0, ht1, rfl⟩; rw [affCross_affine2]; nlinarith

private lemma affCross_nonpos_on_openSeg {base dir a b : E2}
    (ha : affCross base dir a ≤ 0) (hb : affCross base dir b ≤ 0) :
    ∀ z ∈ openSeg a b, affCross base dir z ≤ 0 := by
  rintro z ⟨t, ht0, ht1, rfl⟩; rw [affCross_affine2]; nlinarith

private lemma affCross_nonneg_on_triClosed {base dir a b c : E2}
    (ha : 0 ≤ affCross base dir a) (hb : 0 ≤ affCross base dir b) (hc : 0 ≤ affCross base dir c) :
    ∀ z ∈ triClosed a b c, 0 ≤ affCross base dir z := by
  rintro z ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩; rw [affCross_affine3 base dir a b c hsum]; nlinarith

private lemma affCross_nonpos_on_triClosed {base dir a b c : E2}
    (ha : affCross base dir a ≤ 0) (hb : affCross base dir b ≤ 0) (hc : affCross base dir c ≤ 0) :
    ∀ z ∈ triClosed a b c, affCross base dir z ≤ 0 := by
  rintro z ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩; rw [affCross_affine3 base dir a b c hsum]; nlinarith

private lemma not_mem_triClosed_of_affCross_neg {base dir a b c w : E2}
    (ha : 0 ≤ affCross base dir a) (hb : 0 ≤ affCross base dir b) (hc : 0 ≤ affCross base dir c)
    (hw : affCross base dir w < 0) : w ∉ triClosed a b c :=
  fun h => not_le_of_gt hw (affCross_nonneg_on_triClosed ha hb hc w h)

private lemma not_mem_triClosed_of_affCross_pos {base dir a b c w : E2}
    (ha : affCross base dir a ≤ 0) (hb : affCross base dir b ≤ 0) (hc : affCross base dir c ≤ 0)
    (hw : 0 < affCross base dir w) : w ∉ triClosed a b c :=
  fun h => not_le_of_gt hw (affCross_nonpos_on_triClosed ha hb hc w h)

private lemma disjoint_openSeg_of_affCross_pos_nonpos {base dir a b c d : E2}
    (ha : 0 ≤ affCross base dir a) (hb : 0 ≤ affCross base dir b)
    (hab : 0 < affCross base dir a + affCross base dir b)
    (hc : affCross base dir c ≤ 0) (hd : affCross base dir d ≤ 0) :
    Disjoint (openSeg a b) (openSeg c d) := by
  rw [Set.disjoint_left]; intro z hz1 hz2
  exact not_le_of_gt (affCross_pos_on_openSeg ha hb hab z hz1)
    (affCross_nonpos_on_openSeg hc hd z hz2)

private lemma disjoint_openSeg_of_affCross_nonneg_neg {base dir a b c d : E2}
    (ha : 0 ≤ affCross base dir a) (hb : 0 ≤ affCross base dir b)
    (hc : affCross base dir c ≤ 0) (hd : affCross base dir d ≤ 0)
    (hcd : affCross base dir c + affCross base dir d < 0) :
    Disjoint (openSeg a b) (openSeg c d) := by
  rw [Set.disjoint_left]; intro z hz1 hz2
  exact not_le_of_gt (affCross_neg_on_openSeg hc hd hcd z hz2)
    (affCross_nonneg_on_openSeg ha hb z hz1)

private lemma not_mem_openSeg_of_affCross_zero {base dir a b w : E2}
    (ha : affCross base dir a = 0) (hb : affCross base dir b = 0)
    (hw : affCross base dir w ≠ 0) : w ∉ openSeg a b := by
  rintro ⟨t, _, _, h⟩
  have := congrArg (affCross base dir) h
  rw [affCross_affine2, ha, hb] at this
  exact hw (by linarith)

private lemma openSeg_disjoint_of_tri {a b c : E2} (hpos : 0 < cross a b c) :
    Disjoint (openSeg a b) (openSeg b c) ∧
    Disjoint (openSeg b c) (openSeg c a) ∧
    Disjoint (openSeg c a) (openSeg a b) := by
  have h1 : Disjoint (openSeg a b) (openSeg b c) := by
    rw [Set.disjoint_left]; rintro z ⟨t, _, _, rfl⟩ ⟨s, hs0, hs1, h⟩
    have hc := congrArg (affCross a (b - a)) h
    have hL : affCross a (b - a) ((1 - t) • a + t • b) = 0 := by
      rw [affCross_affine2]; unfold affCross; simp [cross_zero_self, cross_zero_right]
    have hR : affCross a (b - a) ((1 - s) • b + s • c) = s * cross a b c := by
      rw [affCross_affine2]; unfold affCross
      simp only [cross_zero_self, ← cross_eq_zero_sub]; ring
    rw [hL, hR] at hc
    nlinarith
  have h2 : Disjoint (openSeg b c) (openSeg c a) := by
    rw [Set.disjoint_left]; rintro z ⟨t, _, _, rfl⟩ ⟨s, hs0, hs1, h⟩
    have hc := congrArg (affCross b (c - b)) h
    have hL : affCross b (c - b) ((1 - t) • b + t • c) = 0 := by
      rw [affCross_affine2]; unfold affCross; simp [cross_zero_self, cross_zero_right]
    have hR : affCross b (c - b) ((1 - s) • c + s • a) = s * cross b c a := by
      rw [affCross_affine2]; unfold affCross
      simp only [cross_zero_self, ← cross_eq_zero_sub]; ring
    rw [hL, hR, ← cross_cyclic] at hc
    nlinarith
  have h3 : Disjoint (openSeg c a) (openSeg a b) := by
    rw [Set.disjoint_left]; rintro z ⟨t, _, _, rfl⟩ ⟨s, hs0, hs1, h⟩
    have hc := congrArg (affCross c (a - c)) h
    have hL : affCross c (a - c) ((1 - t) • c + t • a) = 0 := by
      rw [affCross_affine2]; unfold affCross; simp [cross_zero_self, cross_zero_right]
    have hR : affCross c (a - c) ((1 - s) • a + s • b) = s * cross c a b := by
      rw [affCross_affine2]; unfold affCross
      simp only [cross_zero_self, ← cross_eq_zero_sub]; ring
    rw [hL, hR, cross_cyclic, cross_cyclic] at hc
    nlinarith
  exact ⟨h1, h2, h3⟩

private lemma exists_pos_dist_of_disjoint {A B : Set E2}
    (hA : IsCompact A) (hB : IsCompact B) (hdisj : Disjoint A B) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ A, ∀ y ∈ B, d ≤ ‖x - y‖ := by
  by_cases hAne : A.Nonempty
  · by_cases hBne : B.Nonempty
    · obtain ⟨a, ha, hmin⟩ :=
        hA.exists_isMinOn hAne (Metric.continuous_infDist_pt B).continuousOn
      have ha_notB : a ∉ B := fun h => Set.disjoint_left.mp hdisj ha h
      have hd_pos : 0 < Metric.infDist a B :=
        (hB.isClosed.notMem_iff_infDist_pos hBne).mp ha_notB
      refine ⟨Metric.infDist a B, hd_pos, fun x hx y hy => ?_⟩
      calc Metric.infDist a B ≤ Metric.infDist x B := hmin hx
        _ ≤ dist x y := Metric.infDist_le_dist_of_mem hy
        _ = ‖x - y‖ := dist_eq_norm x y
    · refine ⟨1, zero_lt_one, fun _ _ y hy => absurd ⟨y, hy⟩ hBne⟩
  · refine ⟨1, zero_lt_one, fun x hx _ _ => absurd ⟨x, hx⟩ hAne⟩

private lemma exists_pos_lt_all {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε < f i := by
  by_cases hne : Nonempty ι
  · let m := Finset.univ.inf' Finset.univ_nonempty f
    have hm : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hf i
    refine ⟨m / 2, half_pos hm, fun i => ?_⟩
    linarith [Finset.inf'_le f (Finset.mem_univ i)]
  · exact ⟨1, zero_lt_one, fun i => False.elim (hne ⟨i⟩)⟩

/-- If `z ∈ openSeg p₁ p₂` lies inside `triClosed a b c` while `p₂ ∉ triClosed a b c`, then
`openSeg p₁ p₂` intersects one of the three closed boundary edges of `triClosed a b c`. -/
private lemma triClosed_exit_to_boundary {p₁ p₂ a b c z : E2}
    (hpos : 0 < cross a b c)
    (hz_seg : z ∈ openSeg p₁ p₂)
    (hz_tri : z ∈ triClosed a b c)
    (hp2_out : p₂ ∉ triClosed a b c) :
    ∃ q ∈ openSeg p₁ p₂, q ∈ closedSeg a b ∨ q ∈ closedSeg b c ∨ q ∈ closedSeg c a := by
  rcases hz_seg with ⟨t₀, ht₀0, ht₀1, rfl⟩
  let γ : ℝ → E2 := fun t => (1 - t) • p₁ + t • p₂
  let S : Set ℝ := {t : ℝ | t ∈ Set.Icc t₀ 1 ∧ γ t ∈ triClosed a b c}
  have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, le_of_lt ht₀1⟩, hz_tri⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ht => ht.1.2⟩
  let tstar : ℝ := sSup S
  have ht₀_le : t₀ ≤ tstar := le_csSup hS_bdd ⟨⟨le_rfl, le_of_lt ht₀1⟩, hz_tri⟩
  have htstar_le : tstar ≤ 1 := csSup_le hS_ne fun _ ht => ht.1.2
  have htri_eq : triClosed a b c = {x : E2 | 0 ≤ cross a b x ∧ 0 ≤ cross b c x ∧ 0 ≤ cross c a x} := by
    ext x; constructor
    · rintro ⟨α, β, γ', hα, hβ, hγ', hsum, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · have : cross a b (α • a + β • b + γ' • c) = γ' * cross a b c := by
          unfold cross; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have h0 : α * a 0 + β * b 0 + γ' * c 0 - a 0 = β * (b 0 - a 0) + γ' * (c 0 - a 0) := by
            have : a 0 = (α + β + γ') * a 0 := by rw [hsum, one_mul]
            linarith
          have h1 : α * a 1 + β * b 1 + γ' * c 1 - a 1 = β * (b 1 - a 1) + γ' * (c 1 - a 1) := by
            have : a 1 = (α + β + γ') * a 1 := by rw [hsum, one_mul]
            linarith
          rw [h0, h1]; ring
        rw [this]; exact mul_nonneg hγ' (le_of_lt hpos)
      · have : cross b c (α • a + β • b + γ' • c) = α * cross a b c := by
          unfold cross; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have h0 : α * a 0 + β * b 0 + γ' * c 0 - b 0 = α * (a 0 - b 0) + γ' * (c 0 - b 0) := by
            have : b 0 = (α + β + γ') * b 0 := by rw [hsum, one_mul]
            linarith
          have h1 : α * a 1 + β * b 1 + γ' * c 1 - b 1 = α * (a 1 - b 1) + γ' * (c 1 - b 1) := by
            have : b 1 = (α + β + γ') * b 1 := by rw [hsum, one_mul]
            linarith
          rw [h0, h1]; ring
        rw [this]; exact mul_nonneg hα (le_of_lt hpos)
      · have : cross c a (α • a + β • b + γ' • c) = β * cross a b c := by
          unfold cross; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have h0 : α * a 0 + β * b 0 + γ' * c 0 - c 0 = α * (a 0 - c 0) + β * (b 0 - c 0) := by
            have : c 0 = (α + β + γ') * c 0 := by rw [hsum, one_mul]
            linarith
          have h1 : α * a 1 + β * b 1 + γ' * c 1 - c 1 = α * (a 1 - c 1) + β * (b 1 - c 1) := by
            have : c 1 = (α + β + γ') * c 1 := by rw [hsum, one_mul]
            linarith
          rw [h0, h1]; ring
        rw [this]; exact mul_nonneg hβ (le_of_lt hpos)
    · rintro ⟨h1, h2, h3⟩
      have hsum_c : cross x b c + cross a x c + cross a b x = cross a b c := by unfold cross; ring
      have hc1 : cross x b c = cross b c x := cross_cyclic x b c
      have hc2 : cross a x c = cross c a x := by rw [cross_cyclic, cross_cyclic]
      refine ⟨cross b c x / cross a b c, cross c a x / cross a b c, cross a b x / cross a b c,
        div_nonneg h2 (le_of_lt hpos), div_nonneg h3 (le_of_lt hpos), div_nonneg h1 (le_of_lt hpos), ?_, ?_⟩
      · field_simp [ne_of_gt hpos]; linarith
      · apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; unfold cross; field_simp [ne_of_gt hpos]; ring)
  have hcont_c : ∀ u v : E2, Continuous (fun t : ℝ => cross u v (γ t)) := fun u v => by
    unfold cross
    have h0 : Continuous (fun t : ℝ => (γ t) 0) :=
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0).comp
        (((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const))
    have h1 : Continuous (fun t : ℝ => (γ t) 1) :=
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1).comp
        (((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const))
    exact (continuous_const.mul (h1.sub continuous_const)).sub (continuous_const.mul (h0.sub continuous_const))
  have hS_closed : IsClosed S := by
    have hEq : S = Set.Icc t₀ 1 ∩ {t | 0 ≤ cross a b (γ t)} ∩ {t | 0 ≤ cross b c (γ t)} ∩ {t | 0 ≤ cross c a (γ t)} := by
      ext t; simp only [S, htri_eq, Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
    rw [hEq]
    exact ((isClosed_Icc.inter (isClosed_le continuous_const (hcont_c a b))).inter
      (isClosed_le continuous_const (hcont_c b c))).inter (isClosed_le continuous_const (hcont_c c a))
  have htstar_mem : tstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have htstar_lt1 : tstar < 1 := by
    refine lt_of_le_of_ne htstar_le fun heq => ?_
    have : γ 1 ∈ triClosed a b c := heq ▸ htstar_mem.2
    simp only [γ, sub_self, zero_smul, one_smul, zero_add] at this
    exact hp2_out this
  refine ⟨γ tstar, ⟨tstar, lt_of_lt_of_le ht₀0 ht₀_le, htstar_lt1, rfl⟩, ?_⟩
  have hmem := htstar_mem.2
  rw [htri_eq] at hmem
  -- At least one of the 3 cross products must vanish at tstar, otherwise by continuity tstar + δ ∈ S
  by_contra hnone
  push Not at hnone
  have h1_pos : 0 < cross a b (γ tstar) := by
    refine lt_of_le_of_ne hmem.1 fun heq => hnone.1 ?_
    rcases htstar_mem.2 with ⟨α, β, γ', hα, hβ, hγ', hsum, hpt⟩
    have hc : cross a b (γ tstar) = γ' * cross a b c := by
      rw [hpt]; unfold cross; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h0 : α * a 0 + β * b 0 + γ' * c 0 - a 0 = β * (b 0 - a 0) + γ' * (c 0 - a 0) := by
        have : a 0 = (α + β + γ') * a 0 := by rw [hsum, one_mul]
        linarith
      have h1 : α * a 1 + β * b 1 + γ' * c 1 - a 1 = β * (b 1 - a 1) + γ' * (c 1 - a 1) := by
        have : a 1 = (α + β + γ') * a 1 := by rw [hsum, one_mul]
        linarith
      rw [h0, h1]; ring
    rw [← heq] at hc
    have hγ0 : γ' = 0 := by nlinarith
    subst hγ0; exact ⟨β, hβ, by linarith, by rw [hpt, zero_smul, add_zero, show α = 1 - β by linarith]⟩
  have h2_pos : 0 < cross b c (γ tstar) := by
    refine lt_of_le_of_ne hmem.2.1 fun heq => hnone.2.1 ?_
    rcases htstar_mem.2 with ⟨α, β, γ', hα, hβ, hγ', hsum, hpt⟩
    have hc : cross b c (γ tstar) = α * cross a b c := by
      rw [hpt]; unfold cross; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h0 : α * a 0 + β * b 0 + γ' * c 0 - b 0 = α * (a 0 - b 0) + γ' * (c 0 - b 0) := by
        have : b 0 = (α + β + γ') * b 0 := by rw [hsum, one_mul]
        linarith
      have h1 : α * a 1 + β * b 1 + γ' * c 1 - b 1 = α * (a 1 - b 1) + γ' * (c 1 - b 1) := by
        have : b 1 = (α + β + γ') * b 1 := by rw [hsum, one_mul]
        linarith
      rw [h0, h1]; ring
    rw [← heq] at hc
    have hα0 : α = 0 := by nlinarith
    subst hα0; exact ⟨γ', hγ', by linarith, by rw [hpt, zero_smul, zero_add, show β = 1 - γ' by linarith]⟩
  have h3_pos : 0 < cross c a (γ tstar) := by
    refine lt_of_le_of_ne hmem.2.2 fun heq => hnone.2.2 ?_
    rcases htstar_mem.2 with ⟨α, β, γ', hα, hβ, hγ', hsum, hpt⟩
    have hc : cross c a (γ tstar) = β * cross a b c := by
      rw [hpt]; unfold cross; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h0 : α * a 0 + β * b 0 + γ' * c 0 - c 0 = α * (a 0 - c 0) + β * (b 0 - c 0) := by
        have : c 0 = (α + β + γ') * c 0 := by rw [hsum, one_mul]
        linarith
      have h1 : α * a 1 + β * b 1 + γ' * c 1 - c 1 = α * (a 1 - c 1) + β * (b 1 - c 1) := by
        have : c 1 = (α + β + γ') * c 1 := by rw [hsum, one_mul]
        linarith
      rw [h0, h1]; ring
    rw [← heq] at hc
    have hβ0 : β = 0 := by nlinarith
    subst hβ0; exact ⟨α, hα, by linarith, by rw [hpt, zero_smul, add_zero, show γ' = 1 - α by linarith, add_comm]⟩
  have hopen : IsOpen ({t : ℝ | 0 < cross a b (γ t)} ∩ {t | 0 < cross b c (γ t)} ∩ {t | 0 < cross c a (γ t)}) :=
    ((isOpen_lt continuous_const (hcont_c a b)).inter (isOpen_lt continuous_const (hcont_c b c))).inter
      (isOpen_lt continuous_const (hcont_c c a))
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen tstar ⟨⟨h1_pos, h2_pos⟩, h3_pos⟩
  let t' : ℝ := tstar + min (r / 2) ((1 - tstar) / 2)
  have ht'_gt : tstar < t' := by linarith [lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr htstar_lt1))]
  have ht'_le1 : t' ≤ 1 := by linarith [min_le_right (r / 2) ((1 - tstar) / 2)]
  have ht'_ball : t' ∈ Metric.ball tstar r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht'_gt)]
    have := min_le_left (r / 2) ((1 - tstar) / 2)
    linarith
  have hpos' := hball ht'_ball
  have ht'_S : t' ∈ S := ⟨⟨by linarith, ht'_le1⟩, by rw [htri_eq]; exact ⟨le_of_lt hpos'.1.1, le_of_lt hpos'.1.2, le_of_lt hpos'.2⟩⟩
  exact not_le_of_gt ht'_gt (le_csSup hS_bdd ht'_S)

/-! Section 2: Polyline Refinement & Graph Helpers -/

private lemma polyline_seg {k : ℕ} (q : Fin (k + 2) → E2) (i : Fin (k + 1))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    polyline q ⟨((i.val : ℝ) + s) / ((k + 1 : ℕ) : ℝ),
      div_nonneg (by positivity) (by positivity),
      (div_le_one (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))).mpr
        (by
          have h1 : (i.val : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast i.isLt
          linarith)⟩ =
    (1 - s) • q ⟨i.val, by omega⟩ + s • q ⟨i.val + 1, by omega⟩ := by
  unfold polyline
  have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hmul : (((i.val : ℝ) + s) / ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) = (i.val : ℝ) + s :=
    div_mul_cancel₀ _ (ne_of_gt hkpos)
  dsimp only
  simp only [hmul]
  by_cases hs : s < 1
  · have hfl : ⌊(i.val : ℝ) + s⌋₊ = i.val := by
      rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨by linarith, by push_cast; linarith⟩
    have hmin : min k i.val = i.val := Nat.min_eq_right (by omega)
    simp only [hfl, hmin]
    rw [show (i.val : ℝ) + s - (i.val : ℝ) = s by ring]
  · have hs_eq : s = 1 := le_antisymm hs1 (not_lt.mp hs)
    subst hs_eq
    have hfl : ⌊(i.val : ℝ) + 1⌋₊ = i.val + 1 := by
      have hcast : ((i.val + 1 : ℕ) : ℝ) = (i.val : ℝ) + 1 := by push_cast; rfl
      rw [← hcast, Nat.floor_natCast]
    simp only [hfl]
    by_cases hilt : i.val < k
    · have hmin : min k (i.val + 1) = i.val + 1 := Nat.min_eq_right (by omega)
      simp only [hmin]
      rw [show (i.val : ℝ) + 1 - ((i.val + 1 : ℕ) : ℝ) = 0 by push_cast; ring]; simp
    · have hik : i.val = k := by omega
      have hmin : min k (i.val + 1) = k := Nat.min_eq_left (by omega)
      simp only [hmin]
      rw [show (i.val : ℝ) + 1 - (k : ℝ) = 1 by rw [hik]; ring]
      have hfin : (⟨k + 1, by omega⟩ : Fin (k + 2)) = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp [hfin]

private lemma refine_polyline {k : ℕ} (q : Fin (k + 2) → E2) :
    ∃ (k' : ℕ) (_ : 1 ≤ k') (q' : Fin (k' + 2) → E2),
      q' 0 = q 0 ∧ q' (Fin.last (k' + 1)) = q (Fin.last (k + 1)) ∧
      ∀ t : Set.Icc (0 : ℝ) 1, polyline q' t = polyline q t := by
  by_cases hk : 1 ≤ k
  · exact ⟨k, hk, q, rfl, rfl, fun _ => rfl⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    let mid : E2 := (1 / 2 : ℝ) • q 0 + (1 / 2 : ℝ) • q 1
    let q' : Fin 3 → E2 := fun i =>
      if i.val = 0 then q 0 else if i.val = 1 then mid else q 1
    refine ⟨1, le_rfl, q', rfl, rfl, fun t => ?_⟩
    have hq_val : polyline q t = (1 - t.1) • q 0 + t.1 • q 1 := by
      have h := polyline_seg q ⟨0, by omega⟩ (s := t.1) t.2.1 t.2.2
      have harg : (⟨((0 : ℕ) + t.1) / ((0 + 1 : ℕ) : ℝ), div_nonneg (by linarith [t.2.1]) (by norm_num),
          (div_le_one (by norm_num)).mpr (by norm_num; linarith [t.2.2])⟩ : Set.Icc (0 : ℝ) 1) = t := by
        apply Subtype.ext; dsimp; ring
      rw [harg] at h
      simpa using h
    rw [hq_val]
    by_cases ht : t.1 ≤ 1 / 2
    · have h1 := polyline_seg q' ⟨0, by omega⟩ (s := 2 * t.1) (by linarith [t.2.1]) (by linarith)
      have harg : (⟨((0 : ℕ) + 2 * t.1) / ((1 + 1 : ℕ) : ℝ), div_nonneg (by linarith [t.2.1]) (by norm_num),
          (div_le_one (by norm_num)).mpr (by norm_num; linarith)⟩ : Set.Icc (0 : ℝ) 1) = t := by
        apply Subtype.ext; dsimp; ring
      rw [harg] at h1; rw [h1]
      change (1 - 2 * t.1) • q 0 + (2 * t.1) • ((1 / 2 : ℝ) • q 0 + (1 / 2 : ℝ) • q 1) =
        (1 - t.1) • q 0 + t.1 • q 1
      apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    · have h1 := polyline_seg q' ⟨1, by omega⟩ (s := 2 * t.1 - 1) (by linarith) (by linarith [t.2.2])
      have harg : (⟨((1 : ℕ) + (2 * t.1 - 1)) / ((1 + 1 : ℕ) : ℝ), div_nonneg (by linarith) (by norm_num),
          (div_le_one (by norm_num)).mpr (by norm_num; linarith [t.2.2])⟩ : Set.Icc (0 : ℝ) 1) = t := by
        apply Subtype.ext; dsimp; ring
      rw [harg] at h1; rw [h1]
      change (1 - (2 * t.1 - 1)) • ((1 / 2 : ℝ) • q 0 + (1 / 2 : ℝ) • q 1) + (2 * t.1 - 1) • q 1 =
        (1 - t.1) • q 0 + t.1 • q 1
      apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)

private noncomputable def vertexPt {m : ℕ} {G : SimpleGraph (Fin m)} (v : Fin m) :
    GraphReal m G :=
  ⟨fun w => if w = v then 1 else 0,
    fun w => by dsimp only; split_ifs <;> norm_num,
    by simp,
    ⟨v, v, Or.inl rfl, fun w hw => by
      dsimp only at hw; by_contra h; push Not at h; exact hw (if_neg h.1)⟩⟩

private lemma affineGraphMap_vertexPt {m : ℕ} {G : SimpleGraph (Fin m)}
    (p : Fin m → E2) (v : Fin m) :
    affineGraphMap (G := G) p (vertexPt v) = p v := by
  change (∑ w : Fin m, (if w = v then (1 : ℝ) else 0) • p w) = p v
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw; simp [hw]
  · intro h; exact absurd (Finset.mem_univ v) h

private noncomputable def edgePt {m : ℕ} {G : SimpleGraph (Fin m)} {a b : Fin m}
    (hab : G.Adj a b) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : GraphReal m G :=
  ⟨fun w => if w = a then 1 - s else if w = b then s else 0,
    fun w => by dsimp only; split_ifs <;> linarith,
    by
      have hne : a ≠ b := hab.ne
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩)]
      have hz : ∑ w ∈ (Finset.univ.erase a).erase b,
          (if w = a then 1 - s else if w = b then s else 0) = 0 :=
        Finset.sum_eq_zero fun w hw => by
          have hwb : w ≠ b := (Finset.mem_erase.mp hw).1
          have hwa : w ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          rw [if_neg hwa, if_neg hwb]
      rw [hz, if_pos rfl, if_neg hne.symm, if_pos rfl]; ring,
    ⟨a, b, Or.inr hab, fun w hw => by
      dsimp only at hw; by_contra h; push Not at h
      rw [if_neg h.1, if_neg h.2] at hw; exact hw rfl⟩⟩

private lemma affineGraphMap_edgePt {m : ℕ} {G : SimpleGraph (Fin m)}
    (p : Fin m → E2) {a b : Fin m} (hab : G.Adj a b) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    affineGraphMap (G := G) p (edgePt hab hs0 hs1) = (1 - s) • p a + s • p b := by
  have hne : a ≠ b := hab.ne
  change (∑ w : Fin m, (if w = a then 1 - s else if w = b then s else 0) • p w) = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩)]
  have hz : ∑ w ∈ (Finset.univ.erase a).erase b,
      (if w = a then 1 - s else if w = b then s else 0) • p w = 0 :=
    Finset.sum_eq_zero fun w hw => by
      have hwb : w ≠ b := (Finset.mem_erase.mp hw).1
      have hwa : w ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      rw [if_neg hwa, if_neg hwb, zero_smul]
  rw [hz, add_zero, if_pos rfl, if_neg hne.symm, if_pos rfl]

private lemma graph_edges_good {m : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2}
    (hp_inj : Function.Injective (affineGraphMap (G := G) p)) :
    Function.Injective p ∧
    (∀ a b : Fin m, G.Adj a b → ∀ w : Fin m, w ≠ a → w ≠ b → p w ∉ openSeg (p a) (p b)) ∧
    (∀ a₁ b₁ a₂ b₂ : Fin m, G.Adj a₁ b₁ → G.Adj a₂ b₂ →
      ({a₁, b₁} : Finset (Fin m)) ≠ {a₂, b₂} →
      Disjoint (openSeg (p a₁) (p b₁)) (openSeg (p a₂) (p b₂))) := by
  refine ⟨fun a b h => ?_, fun a b hab w hwa hwb ⟨s, hs0, hs1, hpw⟩ => ?_,
    fun a₁ b₁ a₂ b₂ h1 h2 hne => ?_⟩
  · have hpt := hp_inj ((affineGraphMap_vertexPt p a).trans (h.trans (affineGraphMap_vertexPt p b).symm))
    have hval := congrArg (fun x : GraphReal m G => x.1 a) hpt
    change (if a = a then (1 : ℝ) else 0) = (if a = b then 1 else 0) at hval
    rw [if_pos rfl] at hval; by_contra hne; rw [if_neg hne] at hval; norm_num at hval
  · have hpt := hp_inj ((affineGraphMap_vertexPt p w).trans
      (hpw.trans (affineGraphMap_edgePt p hab (le_of_lt hs0) (le_of_lt hs1)).symm))
    have hval := congrArg (fun x : GraphReal m G => x.1 w) hpt
    change (if w = w then (1 : ℝ) else 0) = (if w = a then 1 - s else if w = b then s else 0) at hval
    rw [if_pos rfl, if_neg hwa, if_neg hwb] at hval; norm_num at hval
  · rw [Set.disjoint_left]
    rintro z ⟨s₁, hs₁0, hs₁1, rfl⟩ ⟨s₂, hs₂0, hs₂1, hz2⟩
    have hpt := hp_inj ((affineGraphMap_edgePt p h1 (le_of_lt hs₁0) (le_of_lt hs₁1)).trans
      (hz2.trans (affineGraphMap_edgePt p h2 (le_of_lt hs₂0) (le_of_lt hs₂1)).symm))
    have hmem : ∀ w : Fin m, w ∈ ({a₁, b₁} : Finset (Fin m)) → w ∈ ({a₂, b₂} : Finset (Fin m)) := by
      intro w hw
      have hne0 : (edgePt h1 (le_of_lt hs₁0) (le_of_lt hs₁1)).1 w ≠ 0 := by
        change (if w = a₁ then 1 - s₁ else if w = b₁ then s₁ else 0) ≠ 0
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rw [if_pos rfl]; linarith
        · rw [Finset.mem_singleton.mp hw', if_neg h1.ne.symm, if_pos rfl]; linarith
      rw [hpt] at hne0
      change (if w = a₂ then 1 - s₂ else if w = b₂ then s₂ else 0) ≠ 0 at hne0
      by_contra hnot
      have hwa₂ : w ≠ a₂ := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
      have hwb₂ : w ≠ b₂ := fun h => hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
      rw [if_neg hwa₂, if_neg hwb₂] at hne0; exact hne0 rfl
    exact hne (Finset.eq_of_subset_of_card_le (fun w hw => hmem w hw)
      (by rw [Finset.card_pair h1.ne, Finset.card_pair h2.ne]))

private lemma pair_eq_pair_iff {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) :
    ({a, b} : Finset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm a b

/-! Section 3: Helper to lift `extra = 0` to `extra = 1` -/

set_option maxHeartbeats 800000 in
private theorem lift_extra_zero_to_one
    {m k' : ℕ} (hk' : 1 ≤ k') {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    (huv : u ≠ v) (hnuv : ¬ G.Adj u v) (hp_uv : p u ≠ p v)
    {q' : Fin (k' + 2) → E2}
    (pBase : Fin (m + 2 * k' + 0 + k') → E2)
    (EBase : Finset (Finset (Fin (m + 2 * k' + 0 + k'))))
    (hpBase_G : ∀ w : Fin m, pBase ⟨w.val, by omega⟩ = p w)
    (hpBase_Q : ∀ i : Fin (k' + 2), pBase (polyVert (extra := 0) u v i) = q' i)
    (hpBase_inj : Function.Injective pBase)
    (hEBase_good : IsGoodEdgeSet pBase EBase)
    (hEBase_G : ∀ a b : Fin m, G.Adj a b → ({⟨a.val, by omega⟩, ⟨b.val, by omega⟩} : Finset _) ∈ EBase)
    (huv_not_EBase : ({⟨u.val, by omega⟩, ⟨v.val, by omega⟩} : Finset (Fin (m + 2 * k' + 0 + k'))) ∉ EBase)
    (hcorridor : ∀ i : Fin k',
      let Qi := polyVert (extra := 0) u v ⟨i.val, by omega⟩
      let Qi1 := polyVert (extra := 0) u v ⟨i.val + 1, by omega⟩
      let Li1 := topBdry (extra := 0) u v ⟨i.val + 1, by omega⟩
      let Li2 := topBdry (extra := 0) u v ⟨i.val + 2, by omega⟩
      let Ri1 := botBdry (extra := 0) u v ⟨i.val + 1, by omega⟩
      let Ri2 := botBdry (extra := 0) u v ⟨i.val + 2, by omega⟩
      IsEmptyTri pBase EBase Qi Qi1 Li1 ∧ IsEmptyTri pBase EBase Qi1 Li2 Li1 ∧
      IsEmptyTri pBase EBase Qi1 Qi Ri1 ∧ IsEmptyTri pBase EBase Qi1 Ri1 Ri2) :
    ∃ (extra : ℕ) (p₀ : Fin (m + 2 * k' + extra + k') → E2)
      (E₀ : Finset (Finset (Fin (m + 2 * k' + extra + k')))),
      (∀ w : Fin m, p₀ ⟨w.val, by omega⟩ = p w) ∧
      (∀ i : Fin (k' + 2), p₀ (polyVert (extra := extra) u v i) = q' i) ∧
      Function.Injective p₀ ∧
      IsGoodEdgeSet p₀ E₀ ∧
      (∀ a b : Fin m, G.Adj a b → ({⟨a.val, by omega⟩, ⟨b.val, by omega⟩} : Finset _) ∈ E₀) ∧
      (∀ i : Fin k',
        let Qi := polyVert (extra := extra) u v ⟨i.val, by omega⟩
        let Qi1 := polyVert (extra := extra) u v ⟨i.val + 1, by omega⟩
        let Li1 := topBdry (extra := extra) u v ⟨i.val + 1, by omega⟩
        let Li2 := topBdry (extra := extra) u v ⟨i.val + 2, by omega⟩
        let Ri1 := botBdry (extra := extra) u v ⟨i.val + 1, by omega⟩
        let Ri2 := botBdry (extra := extra) u v ⟨i.val + 2, by omega⟩
        IsEmptyTri p₀ E₀ Qi Qi1 Li1 ∧ IsEmptyTri p₀ E₀ Qi1 Li2 Li1 ∧
        IsEmptyTri p₀ E₀ Qi1 Qi Ri1 ∧ IsEmptyTri p₀ E₀ Qi1 Ri1 Ri2) ∧
      ((∃ w : Fin (m + 2 * k' + extra + k'),
          w ≠ ⟨u.val, by omega⟩ ∧ w ≠ ⟨v.val, by omega⟩ ∧ p₀ w ∈ openSeg (p u) (p v)) ∨
        (∃ a b : Fin (m + 2 * k' + extra + k'),
          ({a, b} : Finset _) ∈ E₀ ∧ ({a, b} : Finset _) ≠ {⟨u.val, by omega⟩, ⟨v.val, by omega⟩} ∧
          ¬ Disjoint (openSeg (p u) (p v)) (openSeg (p₀ a) (p₀ b)))) := by
  by_cases hblocked :
      (∃ w : Fin (m + 2 * k' + 0 + k'),
          w ≠ ⟨u.val, by omega⟩ ∧ w ≠ ⟨v.val, by omega⟩ ∧ pBase w ∈ openSeg (p u) (p v)) ∨
      (∃ a b : Fin (m + 2 * k' + 0 + k'),
          ({a, b} : Finset _) ∈ EBase ∧ ({a, b} : Finset _) ≠ {⟨u.val, by omega⟩, ⟨v.val, by omega⟩} ∧
          ¬ Disjoint (openSeg (p u) (p v)) (openSeg (pBase a) (pBase b)))
  · exact ⟨0, pBase, EBase, hpBase_G, hpBase_Q, hpBase_inj, hEBase_good, hEBase_G, hcorridor, hblocked⟩
  · push Not at hblocked
    obtain ⟨hno_vert, hno_edge⟩ := hblocked
    let emb : Fin (m + 2 * k' + 0 + k') → Fin (m + 2 * k' + 1 + k') := fun w =>
      if h : w.val < m + 2 * k' then ⟨w.val, by omega⟩ else ⟨w.val + 1, by omega⟩
    have hemb_inj : Function.Injective emb := by
      intro a b hab
      have hv := congrArg Fin.val hab
      dsimp only [emb] at hv
      split_ifs at hv <;> (dsimp at hv; exact Fin.ext (by omega))
    let wNew : Fin (m + 2 * k' + 1 + k') := ⟨m + 2 * k', by omega⟩
    have hemb_ne_new : ∀ w, emb w ≠ wNew := fun w h => by
      have hv := congrArg Fin.val h; dsimp only [emb, wNew] at hv; split_ifs at hv <;> (dsimp at hv; omega)
    let mid : E2 := (1 / 2 : ℝ) • p u + (1 / 2 : ℝ) • p v
    have hmid_seg : mid ∈ openSeg (p u) (p v) := ⟨1 / 2, by norm_num, by norm_num, by
      dsimp only [mid]; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]⟩
    have hmid_ne_u : mid ≠ p u := fun h => hp_uv (by
      apply e2_ext
      · have h0 := congrArg (fun z : E2 => z 0) h
        dsimp only [mid] at h0; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0; linarith
      · have h1 := congrArg (fun z : E2 => z 1) h
        dsimp only [mid] at h1; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1; linarith)
    have hmid_ne_v : mid ≠ p v := fun h => hp_uv (by
      apply e2_ext
      · have h0 := congrArg (fun z : E2 => z 0) h
        dsimp only [mid] at h0; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0; linarith
      · have h1 := congrArg (fun z : E2 => z 1) h
        dsimp only [mid] at h1; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1; linarith)
    have hmid_ne_base : ∀ w : Fin (m + 2 * k' + 0 + k'), pBase w ≠ mid := by
      intro w h
      by_cases hwu : w = ⟨u.val, by omega⟩
      · subst hwu; rw [hpBase_G u] at h; exact hmid_ne_u h.symm
      · by_cases hwv : w = ⟨v.val, by omega⟩
        · subst hwv; rw [hpBase_G v] at h; exact hmid_ne_v h.symm
        · exact hno_vert w hwu hwv (h ▸ hmid_seg)
    let p₀ : Fin (m + 2 * k' + 1 + k') → E2 := fun z =>
      if h1 : z.val < m + 2 * k' then pBase ⟨z.val, by omega⟩
      else if h2 : z.val = m + 2 * k' then mid
      else pBase ⟨z.val - 1, by omega⟩
    have hp₀_emb : ∀ w, p₀ (emb w) = pBase w := fun w => by
      by_cases h1 : w.val < m + 2 * k'
      · have he : emb w = ⟨w.val, by omega⟩ := by dsimp only [emb]; rw [dif_pos h1]
        rw [he]; dsimp only [p₀]; rw [dif_pos h1]
      · have he : emb w = ⟨w.val + 1, by omega⟩ := by dsimp only [emb]; rw [dif_neg h1]
        rw [he]; dsimp only [p₀]; rw [dif_neg (by omega), dif_neg (by omega)]
        exact congrArg pBase (Fin.ext rfl)
    have hp₀_new : p₀ wNew = mid := by
      dsimp only [p₀, wNew]; rw [dif_neg (by omega), dif_pos rfl]
    have hemb_G : ∀ w : Fin m, emb ⟨w.val, by omega⟩ = ⟨w.val, by omega⟩ := fun w => by
      dsimp only [emb]; rw [dif_pos (by omega)]
    have hemb_top : ∀ i : Fin (k' + 2), emb (topBdry (extra := 0) u v i) = topBdry (extra := 1) u v i := fun i => by
      dsimp only [topBdry]
      split_ifs with h0 hk0
      · dsimp only [emb]; rw [dif_pos (by omega)]
      · dsimp only [emb]; rw [dif_pos (by omega)]
      · dsimp only [emb]; rw [dif_pos (by omega)]
    have hemb_bot : ∀ i : Fin (k' + 2), emb (botBdry (extra := 0) u v i) = botBdry (extra := 1) u v i := fun i => by
      dsimp only [botBdry]
      split_ifs with h0 hk0
      · dsimp only [emb]; rw [dif_pos (by omega)]
      · dsimp only [emb]; rw [dif_pos (by omega)]
      · dsimp only [emb]; rw [dif_pos (by omega)]
    have hemb_poly : ∀ i : Fin (k' + 2), emb (polyVert (extra := 0) u v i) = polyVert (extra := 1) u v i := fun i => by
      dsimp only [polyVert]
      split_ifs with h0 hk0
      · dsimp only [emb]; rw [dif_pos (by omega)]
      · dsimp only [emb]; rw [dif_pos (by omega)]
      · dsimp only [emb]; rw [dif_neg (by omega)]; ext; dsimp; omega
    let E₀ : Finset (Finset (Fin (m + 2 * k' + 1 + k'))) := EBase.image (Finset.image emb)
    have hmem_E₀_pair : ∀ a b : Fin (m + 2 * k' + 1 + k'), ({a, b} : Finset _) ∈ E₀ ↔
        ∃ a' b' : Fin (m + 2 * k' + 0 + k'), ({a', b'} : Finset _) ∈ EBase ∧ a = emb a' ∧ b = emb b' := by
      intro a b; constructor
      · intro h
        obtain ⟨e, he, himg⟩ := Finset.mem_image.mp h
        have hcard : e.card = 2 := hEBase_good.1 e he
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
        simp only [Finset.image_insert, Finset.image_singleton] at himg
        have hab_ne : a ≠ b := by
          intro heq; subst heq
          have : ({emb x, emb y} : Finset _).card = ({a} : Finset _).card := by rw [himg]; simp
          rw [Finset.card_pair (fun hh => hxy (hemb_inj hh)), Finset.card_singleton] at this; omega
        rcases (pair_eq_pair_iff (fun hh => hxy (hemb_inj hh)) hab_ne).mp himg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨x, y, he, rfl, rfl⟩
        · exact ⟨y, x, by rwa [Finset.pair_comm], rfl, rfl⟩
      · rintro ⟨a', b', he, rfl, rfl⟩
        refine Finset.mem_image.mpr ⟨{a', b'}, he, ?_⟩
        simp
    -- Helper: wNew is not in any corridor triangle (a', b', c')
    have hmid_not_tri : ∀ (a' b' c' : Fin (m + 2 * k' + 0 + k')),
        IsEmptyTri pBase EBase a' b' c' →
        (⟨u.val, by omega⟩ ∉ ({a', b', c'} : Finset _) ∨ ⟨v.val, by omega⟩ ∉ ({a', b', c'} : Finset _)) →
        mid ∉ triClosed (pBase a') (pBase b') (pBase c') := by
      intro a' b' c' ⟨hab, hbc, hca, hpos, hempty⟩ hmiss hmid_in
      have check_exit : ∀ (p₁ p₂ : E2), (p₁ = p u ∧ p₂ = p v ∨ p₁ = p v ∧ p₂ = p u) →
          p₂ ∉ triClosed (pBase a') (pBase b') (pBase c') → False := by
        intro p₁ p₂ hends hp2_out
        have hseg_eq : openSeg p₁ p₂ = openSeg (p u) (p v) := by
          rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact rfl; exact openSeg_symm _ _
        obtain ⟨q, hq_seg, hq_bdry⟩ := triClosed_exit_to_boundary hpos (hseg_eq ▸ hmid_seg) hmid_in hp2_out
        rw [hseg_eq] at hq_seg
        have check_edge : ∀ x y : Fin (m + 2 * k' + 0 + k'),
            ({x, y} : Finset _) ∈ EBase → q ∈ closedSeg (pBase x) (pBase y) → False := by
          intro x y hxy ⟨s, hs0, hs1, hqs⟩
          by_cases hs0' : s = 0
          · subst hs0'; simp only [sub_zero, one_smul, zero_smul, add_zero] at hqs
            by_cases hxu : x = ⟨u.val, by omega⟩
            · subst hxu; rw [hpBase_G u] at hqs
              rcases hq_seg with ⟨t, ht0, ht1, hqt⟩
              rw [hqs] at hqt
              exact hp_uv (e2_ext
                (by have := congrArg (fun z : E2 => z 0) hqt; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; nlinarith)
                (by have := congrArg (fun z : E2 => z 1) hqt; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; nlinarith))
            · by_cases hxv : x = ⟨v.val, by omega⟩
              · subst hxv; rw [hpBase_G v] at hqs
                rcases hq_seg with ⟨t, ht0, ht1, hqt⟩
                rw [hqs] at hqt
                exact hp_uv (e2_ext
                  (by have := congrArg (fun z : E2 => z 0) hqt; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; nlinarith)
                  (by have := congrArg (fun z : E2 => z 1) hqt; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; nlinarith))
              · exact hno_vert x hxu hxv (hqs ▸ hq_seg)
          · by_cases hs1' : s = 1
            · subst hs1'; simp only [sub_self, zero_smul, one_smul, zero_add] at hqs
              by_cases hyu : y = ⟨u.val, by omega⟩
              · subst hyu; rw [hpBase_G u] at hqs
                rcases hq_seg with ⟨t, ht0, ht1, hqt⟩
                rw [hqs] at hqt
                exact hp_uv (e2_ext
                  (by have := congrArg (fun z : E2 => z 0) hqt; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; nlinarith)
                  (by have := congrArg (fun z : E2 => z 1) hqt; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; nlinarith))
              · by_cases hyv : y = ⟨v.val, by omega⟩
                · subst hyv; rw [hpBase_G v] at hqs
                  rcases hq_seg with ⟨t, ht0, ht1, hqt⟩
                  rw [hqs] at hqt
                  exact hp_uv (e2_ext
                    (by have := congrArg (fun z : E2 => z 0) hqt; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; nlinarith)
                    (by have := congrArg (fun z : E2 => z 1) hqt; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; nlinarith))
                · exact hno_vert y hyu hyv (hqs ▸ hq_seg)
            · have hq_op : q ∈ openSeg (pBase x) (pBase y) :=
                ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs0'), lt_of_le_of_ne hs1 hs1', hqs⟩
              have hne_uv : ({x, y} : Finset _) ≠ {⟨u.val, by omega⟩, ⟨v.val, by omega⟩} :=
                fun heq => huv_not_EBase (heq ▸ hxy)
              exact Set.disjoint_left.mp (hno_edge x y hxy hne_uv) hq_seg hq_op
        rcases hq_bdry with h1 | h2 | h3
        · exact check_edge a' b' hab h1
        · exact check_edge b' c' hbc h2
        · exact check_edge c' a' hca h3
      rcases hmiss with hmu | hmv
      · exact check_exit (p v) (p u) (Or.inr ⟨rfl, rfl⟩) (by rw [← hpBase_G u]; exact hempty _ hmu)
      · exact check_exit (p u) (p v) (Or.inl ⟨rfl, rfl⟩) (by rw [← hpBase_G v]; exact hempty _ hmv)
    have hclassify_ext : ∀ z : Fin (m + 2 * k' + 1 + k'), z = wNew ∨ ∃ w, z = emb w := fun z => by
      by_cases h1 : z.val < m + 2 * k'
      · refine Or.inr ⟨⟨z.val, by omega⟩, ?_⟩
        dsimp only [emb]; rw [dif_pos h1]
      · by_cases h2 : z.val = m + 2 * k'
        · exact Or.inl (Fin.ext h2)
        · refine Or.inr ⟨⟨z.val - 1, by omega⟩, ?_⟩
          dsimp only [emb]; rw [dif_neg (by omega)]; ext; dsimp; omega
    refine ⟨1, p₀, E₀, fun w => by rw [← hemb_G w, hp₀_emb, hpBase_G],
      fun i => by rw [← hemb_poly i, hp₀_emb, hpBase_Q], ?_, ?_, ?_, ?_, ?_⟩
    · -- Injective p₀
      intro z₁ z₂ h
      rcases hclassify_ext z₁ with rfl | ⟨w₁, rfl⟩ <;> rcases hclassify_ext z₂ with rfl | ⟨w₂, rfl⟩
      · rfl
      · rw [hp₀_new, hp₀_emb] at h; exact absurd h.symm (hmid_ne_base w₂)
      · rw [hp₀_new, hp₀_emb] at h; exact absurd h (hmid_ne_base w₁)
      · rw [hp₀_emb, hp₀_emb] at h; exact congrArg emb (hpBase_inj h)
    · -- IsGoodEdgeSet p₀ E₀
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        rw [Finset.card_image_of_injective _ hemb_inj]
        exact hEBase_good.1 e' he'
      · intro a b hab z hza hzb
        obtain ⟨a', b', hab', rfl, rfl⟩ := (hmem_E₀_pair a b).mp hab
        rw [hp₀_emb, hp₀_emb]
        rcases hclassify_ext z with rfl | ⟨w, rfl⟩
        · rw [hp₀_new]
          intro hmem
          have hne_uv : ({a', b'} : Finset _) ≠ {⟨u.val, by omega⟩, ⟨v.val, by omega⟩} :=
            fun heq => huv_not_EBase (heq ▸ hab')
          exact Set.disjoint_left.mp (hno_edge a' b' hab' hne_uv) hmid_seg hmem
        · rw [hp₀_emb]
          exact hEBase_good.2.1 a' b' hab' w (fun h => hza (congrArg emb h)) (fun h => hzb (congrArg emb h))
      · intro a₁ b₁ a₂ b₂ h1 h2 hne
        obtain ⟨a₁', b₁', h1', rfl, rfl⟩ := (hmem_E₀_pair a₁ b₁).mp h1
        obtain ⟨a₂', b₂', h2', rfl, rfl⟩ := (hmem_E₀_pair a₂ b₂).mp h2
        rw [hp₀_emb, hp₀_emb, hp₀_emb, hp₀_emb]
        refine hEBase_good.2.2 a₁' b₁' a₂' b₂' h1' h2' fun heq => hne ?_
        have := congrArg (Finset.image emb) heq
        simpa using this
    · -- G edges in E₀
      intro a b hab
      rw [← hemb_G a, ← hemb_G b]
      exact (hmem_E₀_pair _ _).mpr ⟨_, _, hEBase_G a b hab, rfl, rfl⟩
    · -- IsEmptyTri for all 4 corridor triangles
      intro i
      have lift_tri : ∀ (a' b' c' : Fin (m + 2 * k' + 0 + k')),
          IsEmptyTri pBase EBase a' b' c' →
          (⟨u.val, by omega⟩ ∉ ({a', b', c'} : Finset _) ∨ ⟨v.val, by omega⟩ ∉ ({a', b', c'} : Finset _)) →
          IsEmptyTri p₀ E₀ (emb a') (emb b') (emb c') := by
        intro a' b' c' htri hmiss
        refine ⟨(hmem_E₀_pair _ _).mpr ⟨a', b', htri.1, rfl, rfl⟩,
          (hmem_E₀_pair _ _).mpr ⟨b', c', htri.2.1, rfl, rfl⟩,
          (hmem_E₀_pair _ _).mpr ⟨c', a', htri.2.2.1, rfl, rfl⟩,
          by rw [hp₀_emb, hp₀_emb, hp₀_emb]; exact htri.2.2.2.1, fun z hz => ?_⟩
        rw [hp₀_emb, hp₀_emb, hp₀_emb]
        rcases hclassify_ext z with rfl | ⟨w, rfl⟩
        · rw [hp₀_new]; exact hmid_not_tri a' b' c' htri hmiss
        · rw [hp₀_emb]
          refine htri.2.2.2.2 w fun hmem => hz ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with rfl | rfl | rfl <;> tauto
      obtain ⟨hT1, hT2, hT3, hT4⟩ := hcorridor i
      have hQi1_ne_u : polyVert (k' := k') (extra := 0) u v ⟨i.val + 1, by omega⟩ ≠ ⟨u.val, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp only [polyVert] at hv
        rw [dif_neg (by omega), dif_neg (by omega)] at hv; dsimp at hv; omega
      have hQi1_ne_v : polyVert (k' := k') (extra := 0) u v ⟨i.val + 1, by omega⟩ ≠ ⟨v.val, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp only [polyVert] at hv
        rw [dif_neg (by omega), dif_neg (by omega)] at hv; dsimp at hv; omega
      have hLi1_ne_u : topBdry (k' := k') (extra := 0) u v ⟨i.val + 1, by omega⟩ ≠ ⟨u.val, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp only [topBdry] at hv
        rw [dif_neg (by omega), dif_neg (by omega)] at hv; dsimp at hv; omega
      have hLi1_ne_v : topBdry (k' := k') (extra := 0) u v ⟨i.val + 1, by omega⟩ ≠ ⟨v.val, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp only [topBdry] at hv
        rw [dif_neg (by omega), dif_neg (by omega)] at hv; dsimp at hv; omega
      have hRi1_ne_u : botBdry (k' := k') (extra := 0) u v ⟨i.val + 1, by omega⟩ ≠ ⟨u.val, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp only [botBdry] at hv
        rw [dif_neg (by omega), dif_neg (by omega)] at hv; dsimp at hv; omega
      have hRi1_ne_v : botBdry (k' := k') (extra := 0) u v ⟨i.val + 1, by omega⟩ ≠ ⟨v.val, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp only [botBdry] at hv
        rw [dif_neg (by omega), dif_neg (by omega)] at hv; dsimp at hv; omega
      have hQi_ne_v : polyVert (k' := k') (extra := 0) u v ⟨i.val, by omega⟩ ≠ ⟨v.val, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp only [polyVert] at hv
        by_cases hi0 : i.val = 0
        · rw [dif_pos hi0] at hv; exact huv (Fin.ext hv)
        · rw [dif_neg hi0, dif_neg (by omega)] at hv; dsimp at hv; omega
      have hLi2_ne_u : topBdry (k' := k') (extra := 0) u v ⟨i.val + 2, by omega⟩ ≠ ⟨u.val, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp only [topBdry] at hv
        by_cases hik : i.val + 2 = k' + 1
        · rw [dif_neg (by omega), dif_pos hik] at hv; exact huv.symm (Fin.ext hv)
        · rw [dif_neg (by omega), dif_neg hik] at hv; dsimp at hv; omega
      have hRi2_ne_u : botBdry (k' := k') (extra := 0) u v ⟨i.val + 2, by omega⟩ ≠ ⟨u.val, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp only [botBdry] at hv
        by_cases hik : i.val + 2 = k' + 1
        · rw [dif_neg (by omega), dif_pos hik] at hv; exact huv.symm (Fin.ext hv)
        · rw [dif_neg (by omega), dif_neg hik] at hv; dsimp at hv; omega
      have not_mem3 : ∀ {x a b c : Fin (m + 2 * k' + 0 + k')},
          a ≠ x → b ≠ x → c ≠ x → x ∉ ({a, b, c} : Finset _) := fun ha hb hc hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact ha rfl
        · exact hb rfl
        · exact hc rfl
      rw [← hemb_poly ⟨i.val, by omega⟩, ← hemb_poly ⟨i.val + 1, by omega⟩,
        ← hemb_top ⟨i.val + 1, by omega⟩, ← hemb_top ⟨i.val + 2, by omega⟩,
        ← hemb_bot ⟨i.val + 1, by omega⟩, ← hemb_bot ⟨i.val + 2, by omega⟩]
      refine ⟨lift_tri _ _ _ hT1 (Or.inr (not_mem3 hQi_ne_v hQi1_ne_v hLi1_ne_v)),
        lift_tri _ _ _ hT2 (Or.inl (not_mem3 hQi1_ne_u hLi2_ne_u hLi1_ne_u)),
        lift_tri _ _ _ hT3 (Or.inr (not_mem3 hQi1_ne_v hQi_ne_v hRi1_ne_v)),
        lift_tri _ _ _ hT4 (Or.inl (not_mem3 hQi1_ne_u hRi1_ne_u hRi2_ne_u))⟩
    · -- Blocking condition holds via wNew
      left
      refine ⟨wNew, fun h => by have := congrArg Fin.val h; dsimp [wNew] at this; omega,
        fun h => by have := congrArg Fin.val h; dsimp [wNew] at this; omega, by rw [hp₀_new]; exact hmid_seg⟩

/-! Section 4: Base Corridor Construction (`extra = 0`) -/

private structure CorridorData (m k' : ℕ) (G : SimpleGraph (Fin m)) (p : Fin m → E2)
    (u v : Fin m) (q' : Fin (k' + 2) → E2) where
  segLen : Fin (k' + 1) → ℝ
  hsegLen_pos : ∀ j, 0 < segLen j
  uVec : Fin (k' + 1) → E2
  huVec_norm : ∀ j, ‖uVec j‖ = 1
  huVec_dot : ∀ j, dot2 (uVec j) (uVec j) = 1
  hdVec : ∀ j, q' ⟨j.val + 1, by omega⟩ - q' ⟨j.val, by omega⟩ = segLen j • uVec j
  miterVec : Fin k' → E2
  hcross_prev : ∀ i : Fin k', cross 0 (uVec ⟨i.val, by omega⟩) (miterVec i) = 1
  hcross_next : ∀ i : Fin k', cross 0 (uVec ⟨i.val + 1, by omega⟩) (miterVec i) = 1
  M : ℝ
  hM_ge1 : 1 ≤ M
  hmiter_le_M : ∀ i : Fin k', ‖miterVec i‖ ≤ M
  ε : ℝ
  hε_pos : 0 < ε
  hε_cross_miter : ∀ (i₁ i₂ : Fin k') (j : Fin (k' + 1)),
    ε * |cross 0 (miterVec i₁) (miterVec i₂)| < segLen j / 4
  hε_dot_miter : ∀ (i : Fin k') (j₁ j₂ : Fin (k' + 1)),
    ε * |dot2 (uVec j₁) (miterVec i)| < segLen j₂ / 4
  hdist_nonadj : ∀ (j₁ j₂ : Fin (k' + 1)), j₁.val + 2 ≤ j₂.val →
    ∀ x ∈ closedSeg (q' ⟨j₁.val, by omega⟩) (q' ⟨j₁.val + 1, by omega⟩),
    ∀ y ∈ closedSeg (q' ⟨j₂.val, by omega⟩) (q' ⟨j₂.val + 1, by omega⟩),
    2 * M * ε < ‖x - y‖
  hdist_vert : ∀ (w : Fin m) (j : Fin (k' + 1)),
    ¬ (w = u ∧ j.val = 0) → ¬ (w = v ∧ j.val = k') →
    ∀ y ∈ closedSeg (q' ⟨j.val, by omega⟩) (q' ⟨j.val + 1, by omega⟩),
    M * ε < ‖p w - y‖
  hdist_edge : ∀ (a b : Fin m) (j : Fin (k' + 1)), G.Adj a b →
    ¬ ((a = u ∨ b = u) ∧ j.val = 0) → ¬ ((a = v ∨ b = v) ∧ j.val = k') →
    ∀ y ∈ closedSeg (p a) (p b),
    ∀ z ∈ closedSeg (q' ⟨j.val, by omega⟩) (q' ⟨j.val + 1, by omega⟩),
    M * ε < ‖y - z‖
  hwedge_u : ∀ (b : Fin m), G.Adj u b →
    let db := ‖p b - p u‖⁻¹ • (p b - p u)
    0 < dot2 (uVec 0) db →
    2 * ε * dot2 (uVec 0) db < segLen 0 * |cross 0 (uVec 0) db|
  hwedge_v : ∀ (b : Fin m), G.Adj v b →
    let db := ‖p b - p v‖⁻¹ • (p b - p v)
    0 < dot2 (-uVec ⟨k', by omega⟩) db →
    2 * ε * dot2 (-uVec ⟨k', by omega⟩) db < segLen ⟨k', by omega⟩ * |cross 0 (-uVec ⟨k', by omega⟩) db|

private lemma exists_corridorData
    {m k' : ℕ} (hk' : 1 ≤ k') {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    (hp_inj : Function.Injective (affineGraphMap (G := G) p))
    (q' : Fin (k' + 2) → E2)
    (hq'0 : q' 0 = p u) (hq'1 : q' (Fin.last (k' + 1)) = p v)
    (hq'_inj : Function.Injective (polyline q'))
    (hclear' : ∀ t : Set.Icc (0 : ℝ) 1, 0 < t.1 → t.1 < 1 →
      polyline q' t ∉ Set.range (affineGraphMap (G := G) p)) :
    Nonempty (CorridorData m k' G p u v q') := by
  obtain ⟨hp_vert_inj, hG_no_vert, _⟩ := graph_edges_good hp_inj
  let S : Fin (k' + 1) → Set E2 := fun j =>
    closedSeg (q' ⟨j.val, by omega⟩) (q' ⟨j.val + 1, by omega⟩)
  have hS_compact : ∀ j, IsCompact (S j) := fun j => isCompact_closedSeg _ _
  have hS_param : ∀ (j : Fin (k' + 1)) (z : E2), z ∈ S j →
      ∃ t : Set.Icc (0 : ℝ) 1,
        (j.val : ℝ) / ((k' + 1 : ℕ) : ℝ) ≤ t.1 ∧
        t.1 ≤ ((j.val + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ) ∧
        polyline q' t = z := by
    rintro j z ⟨s, hs0, hs1, rfl⟩
    have hjle : (j.val : ℝ) + 1 ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
    let t : Set.Icc (0 : ℝ) 1 := ⟨((j.val : ℝ) + s) / ((k' + 1 : ℕ) : ℝ),
      div_nonneg (by positivity) (by positivity),
      (div_le_one (by positivity : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ))).mpr (by linarith)⟩
    refine ⟨t, div_le_div_of_nonneg_right (by linarith) (by positivity),
      div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity),
      polyline_seg q' j hs0 hs1⟩
  have hq'_bp : ∀ i : Fin (k' + 2),
      polyline q' ⟨(i.val : ℝ) / ((k' + 1 : ℕ) : ℝ),
        div_nonneg (Nat.cast_nonneg _) (by positivity),
        (div_le_one (by positivity : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ))).mpr
          (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt)⟩ = q' i := by
    intro i
    by_cases hi : i.val < k' + 1
    · simpa using polyline_seg q' ⟨i.val, hi⟩ (s := 0) le_rfl zero_le_one
    · have hieq : i.val = k' + 1 := by omega
      have h := polyline_seg q' ⟨k', by omega⟩ (s := 1) zero_le_one le_rfl
      have harg : (⟨((k' : ℝ) + 1) / ((k' + 1 : ℕ) : ℝ), by positivity,
          (div_le_one (by positivity)).mpr (by push_cast; linarith)⟩ : Set.Icc (0 : ℝ) 1) =
          ⟨(i.val : ℝ) / ((k' + 1 : ℕ) : ℝ), div_nonneg (Nat.cast_nonneg _) (by positivity),
            (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt)⟩ := by
        apply Subtype.ext; dsimp; rw [hieq]; push_cast; rfl
      rw [harg] at h
      have hfin : (⟨k' + 1, by omega⟩ : Fin (k' + 2)) = i := Fin.ext hieq.symm
      simpa [hfin] using h
  have hq'_pt_inj : Function.Injective q' := by
    intro i₁ i₂ heq
    have h1 := hq'_inj ((hq'_bp i₁).trans (heq.trans (hq'_bp i₂).symm))
    have hval := congrArg Subtype.val h1; dsimp at hval
    have hkpos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
    exact Fin.ext (Nat.cast_injective ((div_left_inj' (ne_of_gt hkpos)).mp hval))
  let dVec : Fin (k' + 1) → E2 := fun j => q' ⟨j.val + 1, by omega⟩ - q' ⟨j.val, by omega⟩
  let segLen : Fin (k' + 1) → ℝ := fun j => ‖dVec j‖
  have hsegLen_pos : ∀ j : Fin (k' + 1), 0 < segLen j := fun j => by
    apply norm_pos_iff.mpr; apply sub_ne_zero.mpr; intro heq
    have := congrArg Fin.val (hq'_pt_inj heq); dsimp at this; omega
  let uVec : Fin (k' + 1) → E2 := fun j => (segLen j)⁻¹ • dVec j
  have huVec_norm : ∀ j, ‖uVec j‖ = 1 := fun j => by
    dsimp only [uVec]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hsegLen_pos j))]
    exact inv_mul_cancel₀ (ne_of_gt (hsegLen_pos j))
  have huVec_dot : ∀ j, dot2 (uVec j) (uVec j) = 1 := fun j => by
    rw [← norm_sq_E2, huVec_norm j, one_pow]
  have hdVec_eq : ∀ j, dVec j = segLen j • uVec j := fun j => by
    dsimp only [uVec]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hsegLen_pos j)), one_smul]
  have hno_double : ∀ i : Fin k', uVec ⟨i.val, by omega⟩ ≠ -uVec ⟨i.val + 1, by omega⟩ := by
    intro i heq
    let δ : ℝ := min (segLen ⟨i.val, by omega⟩) (segLen ⟨i.val + 1, by omega⟩) / 2
    have hδ_pos : 0 < δ := half_pos (lt_min (hsegLen_pos _) (hsegLen_pos _))
    have hδ_le1 : δ < segLen ⟨i.val, by omega⟩ := by
      dsimp only [δ]
      linarith [min_le_left (segLen ⟨i.val, by omega⟩) (segLen ⟨i.val + 1, by omega⟩),
        hsegLen_pos ⟨i.val, by omega⟩]
    have hδ_le2 : δ < segLen ⟨i.val + 1, by omega⟩ := by
      dsimp only [δ]
      linarith [min_le_right (segLen ⟨i.val, by omega⟩) (segLen ⟨i.val + 1, by omega⟩),
        hsegLen_pos ⟨i.val + 1, by omega⟩]
    let s₁ : ℝ := 1 - δ / segLen ⟨i.val, by omega⟩
    let s₂ : ℝ := δ / segLen ⟨i.val + 1, by omega⟩
    have hs₁0 : 0 ≤ s₁ := by
      have : δ / segLen ⟨i.val, by omega⟩ ≤ 1 := (div_le_one (hsegLen_pos _)).mpr (le_of_lt hδ_le1)
      dsimp only [s₁]; linarith
    have hs₁1 : s₁ < 1 := by
      have : 0 < δ / segLen ⟨i.val, by omega⟩ := div_pos hδ_pos (hsegLen_pos _)
      dsimp only [s₁]; linarith
    have hs₂0 : 0 < s₂ := div_pos hδ_pos (hsegLen_pos _)
    have hs₂1 : s₂ ≤ 1 := (div_le_one (hsegLen_pos _)).mpr (le_of_lt hδ_le2)
    have hpt1 := polyline_seg q' ⟨i.val, by omega⟩ hs₁0 (le_of_lt hs₁1)
    have hpt2 := polyline_seg q' ⟨i.val + 1, by omega⟩ (le_of_lt hs₂0) hs₂1
    have hsame : (1 - s₁) • q' ⟨i.val, by omega⟩ + s₁ • q' ⟨i.val + 1, by omega⟩ =
        (1 - s₂) • q' ⟨i.val + 1, by omega⟩ + s₂ • q' ⟨i.val + 2, by omega⟩ := by
      have hL : (1 - s₁) • q' ⟨i.val, by omega⟩ + s₁ • q' ⟨i.val + 1, by omega⟩ =
          q' ⟨i.val + 1, by omega⟩ - δ • uVec ⟨i.val, by omega⟩ := by
        have h1 : 1 - s₁ = δ / segLen ⟨i.val, by omega⟩ := by dsimp [s₁]; ring
        have h2 : (1 - s₁) • q' ⟨i.val, by omega⟩ + s₁ • q' ⟨i.val + 1, by omega⟩ =
            q' ⟨i.val + 1, by omega⟩ - (1 - s₁) • dVec ⟨i.val, by omega⟩ := by
          dsimp only [dVec]; module
        rw [h2, h1, hdVec_eq, smul_smul, div_mul_cancel₀ _ (ne_of_gt (hsegLen_pos _))]
      have hR : (1 - s₂) • q' ⟨i.val + 1, by omega⟩ + s₂ • q' ⟨i.val + 2, by omega⟩ =
          q' ⟨i.val + 1, by omega⟩ + δ • uVec ⟨i.val + 1, by omega⟩ := by
        have h2 : (1 - s₂) • q' ⟨i.val + 1, by omega⟩ + s₂ • q' ⟨i.val + 2, by omega⟩ =
            q' ⟨i.val + 1, by omega⟩ + s₂ • dVec ⟨i.val + 1, by omega⟩ := by
          dsimp only [dVec]; module
        rw [h2, hdVec_eq, smul_smul, div_mul_cancel₀ _ (ne_of_gt (hsegLen_pos _))]
      rw [hL, hR, heq, smul_neg, sub_neg_eq_add]
    have ht_eq := hq'_inj (hpt1.trans (hsame.trans hpt2.symm))
    have hval := congrArg Subtype.val ht_eq; dsimp at hval
    have hkpos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
    have hlin := (div_left_inj' (ne_of_gt hkpos)).mp hval
    push_cast at hlin; linarith
  let miterDenom : Fin k' → ℝ := fun i => 1 + dot2 (uVec ⟨i.val, by omega⟩) (uVec ⟨i.val + 1, by omega⟩)
  have hmiterDenom_pos : ∀ i : Fin k', 0 < miterDenom i := fun i =>
    dot2_unit_add_pos (huVec_dot _) (huVec_dot _) (hno_double i)
  let miterVec : Fin k' → E2 := fun i =>
    (miterDenom i)⁻¹ • rot90 (uVec ⟨i.val, by omega⟩ + uVec ⟨i.val + 1, by omega⟩)
  have hcross_u_miter_prev : ∀ i : Fin k', cross 0 (uVec ⟨i.val, by omega⟩) (miterVec i) = 1 := fun i => by
    dsimp only [miterVec]
    rw [cross_zero_smul_right, cross_rot90, dot2_add_right, huVec_dot]
    exact inv_mul_cancel₀ (ne_of_gt (hmiterDenom_pos i))
  have hcross_u_miter_next : ∀ i : Fin k', cross 0 (uVec ⟨i.val + 1, by omega⟩) (miterVec i) = 1 := fun i => by
    dsimp only [miterVec]
    rw [cross_zero_smul_right, cross_rot90, dot2_add_right, huVec_dot, dot2_comm, add_comm]
    exact inv_mul_cancel₀ (ne_of_gt (hmiterDenom_pos i))
  let M : ℝ := 1 + Finset.univ.sup' ⟨⟨0, hk'⟩, Finset.mem_univ _⟩ (fun i : Fin k' => ‖miterVec i‖)
  have hM_ge1 : 1 ≤ M := by
    have : 0 ≤ Finset.univ.sup' ⟨⟨0, hk'⟩, Finset.mem_univ _⟩ (fun i : Fin k' => ‖miterVec i‖) :=
      le_trans (norm_nonneg _) (Finset.le_sup' (fun i : Fin k' => ‖miterVec i‖) (Finset.mem_univ ⟨0, hk'⟩))
    linarith
  have hM_pos : 0 < M := by linarith
  have hmiter_le_M : ∀ i : Fin k', ‖miterVec i‖ ≤ M := fun i => by
    linarith [Finset.le_sup' (fun i : Fin k' => ‖miterVec i‖) (Finset.mem_univ i)]
  have hS_disj_nonadj : ∀ (i j : Fin (k' + 1)), i.val + 2 ≤ j.val → Disjoint (S i) (S j) := by
    intro i j hij; rw [Set.disjoint_left]; intro z hzi hzj
    obtain ⟨t₁, _, ht₁_hi, ht₁_eq⟩ := hS_param i z hzi
    obtain ⟨t₂, ht₂_lo, _, ht₂_eq⟩ := hS_param j z hzj
    have hval := congrArg Subtype.val (hq'_inj (ht₁_eq.trans ht₂_eq.symm))
    have hkpos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
    have hlt : ((i.val + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ) < (j.val : ℝ) / ((k' + 1 : ℕ) : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast (by omega : i.val + 1 < j.val)) hkpos
    linarith
  have hp_not_mem_S : ∀ (w : Fin m) (j : Fin (k' + 1)),
      ¬ (w = u ∧ j.val = 0) → ¬ (w = v ∧ j.val = k') → p w ∉ S j := by
    intro w j hnu hnv hmem
    obtain ⟨t, ht_lo, ht_hi, hteq⟩ := hS_param j (p w) hmem
    have hrange : polyline q' t ∈ Set.range (affineGraphMap (G := G) p) :=
      ⟨vertexPt w, (affineGraphMap_vertexPt p w).trans hteq.symm⟩
    by_cases ht0 : t.1 = 0
    · have hts : t = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext ht0
      have h0eq : polyline q' ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p u := by simpa [hq'0] using hq'_bp 0
      have hwu : w = u := hp_vert_inj (hteq.symm.trans (hts ▸ h0eq))
      have hj0 : j.val = 0 := by
        have hkpos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
        have : (j.val : ℝ) ≤ 0 := by have := (div_le_iff₀ hkpos).mp (ht0 ▸ ht_lo); linarith
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      exact hnu ⟨hwu, hj0⟩
    · by_cases ht1 : t.1 = 1
      · have hts : t = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext ht1
        have h1eq : polyline q' ⟨1, right_mem_Icc.mpr zero_le_one⟩ = p v := by
          have := hq'_bp (Fin.last (k' + 1))
          have harg : (⟨((Fin.last (k' + 1)).val : ℝ) / ((k' + 1 : ℕ) : ℝ),
              div_nonneg (Nat.cast_nonneg _) (by positivity),
              (div_le_one (by positivity)).mpr (by simp)⟩ : Set.Icc (0 : ℝ) 1) =
              ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
            apply Subtype.ext; dsimp [Fin.last]; exact div_self (by positivity)
          rw [harg] at this; exact this.trans hq'1
        have hwv : w = v := hp_vert_inj (hteq.symm.trans (hts ▸ h1eq))
        have hjk : j.val = k' := by
          have hkpos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
          have : ((k' + 1 : ℕ) : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by
            have := (le_div_iff₀ hkpos).mp (ht1 ▸ ht_hi); linarith
          have hnat : k' + 1 ≤ j.val + 1 := by exact_mod_cast this
          omega
        exact hnv ⟨hwv, hjk⟩
      · exact hclear' t (lt_of_le_of_ne t.2.1 (Ne.symm ht0)) (lt_of_le_of_ne t.2.2 ht1) hrange
  have hG_edge_disj_S : ∀ (a b : Fin m) (j : Fin (k' + 1)), G.Adj a b →
      ¬ ((a = u ∨ b = u) ∧ j.val = 0) → ¬ ((a = v ∨ b = v) ∧ j.val = k') →
      Disjoint (closedSeg (p a) (p b)) (S j) := by
    intro a b j hab hnu hnv; rw [Set.disjoint_left]; rintro z ⟨s, hs0, hs1, rfl⟩ hmem
    obtain ⟨t, ht_lo, ht_hi, hteq⟩ := hS_param j _ hmem
    have hrange : polyline q' t ∈ Set.range (affineGraphMap (G := G) p) :=
      ⟨edgePt hab hs0 hs1, (affineGraphMap_edgePt p hab hs0 hs1).trans hteq.symm⟩
    by_cases ht0 : t.1 = 0
    · have hts : t = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext ht0
      have h0eq : polyline q' ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p u := by simpa [hq'0] using hq'_bp 0
      have hpu_eq : (1 - s) • p a + s • p b = p u := hteq.symm.trans (hts ▸ h0eq)
      have hj0 : j.val = 0 := by
        have hkpos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
        have : (j.val : ℝ) ≤ 0 := by have := (div_le_iff₀ hkpos).mp (ht0 ▸ ht_lo); linarith
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      by_cases hs0' : s = 0
      · subst hs0'; simp only [sub_zero, one_smul, zero_smul, add_zero] at hpu_eq
        exact hnu ⟨Or.inl (hp_vert_inj hpu_eq), hj0⟩
      · by_cases hs1' : s = 1
        · subst hs1'; simp only [sub_self, zero_smul, one_smul, zero_add] at hpu_eq
          exact hnu ⟨Or.inr (hp_vert_inj hpu_eq), hj0⟩
        · have hu_ab : u = a ∨ u = b := by
            by_contra hne; push Not at hne
            exact hG_no_vert a b hab u hne.1 hne.2
              ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs0'), lt_of_le_of_ne hs1 hs1', hpu_eq.symm⟩
          exact hnu ⟨hu_ab.imp Eq.symm Eq.symm, hj0⟩
    · by_cases ht1 : t.1 = 1
      · have hts : t = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext ht1
        have h1eq : polyline q' ⟨1, right_mem_Icc.mpr zero_le_one⟩ = p v := by
          have := hq'_bp (Fin.last (k' + 1))
          have harg : (⟨((Fin.last (k' + 1)).val : ℝ) / ((k' + 1 : ℕ) : ℝ),
              div_nonneg (Nat.cast_nonneg _) (by positivity),
              (div_le_one (by positivity)).mpr (by simp)⟩ : Set.Icc (0 : ℝ) 1) =
              ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
            apply Subtype.ext; dsimp [Fin.last]; exact div_self (by positivity)
          rw [harg] at this; exact this.trans hq'1
        have hpv_eq : (1 - s) • p a + s • p b = p v := hteq.symm.trans (hts ▸ h1eq)
        have hjk : j.val = k' := by
          have hkpos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
          have : ((k' + 1 : ℕ) : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by
            have := (le_div_iff₀ hkpos).mp (ht1 ▸ ht_hi); linarith
          have hnat : k' + 1 ≤ j.val + 1 := by exact_mod_cast this
          omega
        by_cases hs0' : s = 0
        · subst hs0'; simp only [sub_zero, one_smul, zero_smul, add_zero] at hpv_eq
          exact hnv ⟨Or.inl (hp_vert_inj hpv_eq), hjk⟩
        · by_cases hs1' : s = 1
          · subst hs1'; simp only [sub_self, zero_smul, one_smul, zero_add] at hpv_eq
            exact hnv ⟨Or.inr (hp_vert_inj hpv_eq), hjk⟩
          · have hv_ab : v = a ∨ v = b := by
              by_contra hne; push Not at hne
              exact hG_no_vert a b hab v hne.1 hne.2
                ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs0'), lt_of_le_of_ne hs1 hs1', hpv_eq.symm⟩
            exact hnv ⟨hv_ab.imp Eq.symm Eq.symm, hjk⟩
      · exact hclear' t (lt_of_le_of_ne t.2.1 (Ne.symm ht0)) (lt_of_le_of_ne t.2.2 ht1) hrange
  have hG_angle_u : ∀ b : Fin m, G.Adj u b →
      let db := ‖p b - p u‖⁻¹ • (p b - p u)
      0 < dot2 (uVec 0) db → cross 0 (uVec 0) db ≠ 0 := by
    intro b hub db hdot hcr
    have hbn : 0 < ‖p b - p u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hub.ne.symm (hp_vert_inj h)))
    have hdb_dot : dot2 db db = 1 := by
      rw [← norm_sq_E2]; dsimp only [db]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hbn), inv_mul_cancel₀ (ne_of_gt hbn), one_pow]
    have heq : uVec 0 = db := unit_eq_of_dot2_pos_cross_zero (huVec_dot 0) hdb_dot hdot hcr
    let δ : ℝ := min (segLen 0) ‖p b - p u‖ / 2
    have hδ_pos : 0 < δ := half_pos (lt_min (hsegLen_pos 0) hbn)
    have hs1_lt : δ / segLen 0 < 1 := (div_lt_one (hsegLen_pos 0)).mpr (by
      dsimp only [δ]; linarith [min_le_left (segLen 0) ‖p b - p u‖, hsegLen_pos 0])
    have hs2_lt : δ / ‖p b - p u‖ < 1 := (div_lt_one hbn).mpr (by
      dsimp only [δ]; linarith [min_le_right (segLen 0) ‖p b - p u‖, hbn])
    have hpt_q := polyline_seg q' 0 (s := δ / segLen 0) (le_of_lt (div_pos hδ_pos (hsegLen_pos 0))) (le_of_lt hs1_lt)
    have hpt_G := affineGraphMap_edgePt p hub (s := δ / ‖p b - p u‖) (le_of_lt (div_pos hδ_pos hbn)) (le_of_lt hs2_lt)
    have hsame : (1 - δ / segLen 0) • q' ⟨0, by omega⟩ + (δ / segLen 0) • q' ⟨1, by omega⟩ =
        (1 - δ / ‖p b - p u‖) • p u + (δ / ‖p b - p u‖) • p b := by
      have hL : (1 - δ / segLen 0) • q' ⟨0, by omega⟩ + (δ / segLen 0) • q' ⟨1, by omega⟩ =
          p u + δ • uVec 0 := by
        have h1 : (1 - δ / segLen 0) • q' ⟨0, by omega⟩ + (δ / segLen 0) • q' ⟨1, by omega⟩ =
            q' ⟨0, by omega⟩ + (δ / segLen 0) • (q' ⟨1, by omega⟩ - q' ⟨0, by omega⟩) := by module
        have hd0 : q' ⟨1, by omega⟩ - q' ⟨0, by omega⟩ = dVec 0 := rfl
        rw [h1, hd0, show q' ⟨0, by omega⟩ = p u from hq'0, hdVec_eq 0, smul_smul,
          div_mul_cancel₀ _ (ne_of_gt (hsegLen_pos 0))]
      have hR : (1 - δ / ‖p b - p u‖) • p u + (δ / ‖p b - p u‖) • p b = p u + δ • db := by
        have h1 : (1 - δ / ‖p b - p u‖) • p u + (δ / ‖p b - p u‖) • p b =
            p u + (δ / ‖p b - p u‖) • (p b - p u) := by module
        rw [h1]; dsimp only [db]; rw [smul_smul, div_eq_mul_inv]
      rw [hL, hR, heq]
    have ht0_pos' : 0 < ((0 : ℕ) + δ / segLen 0) / ((k' + 1 : ℕ) : ℝ) :=
      div_pos (by simp [div_pos hδ_pos (hsegLen_pos 0)]) (by positivity)
    have ht0_lt1' : ((0 : ℕ) + δ / segLen 0) / ((k' + 1 : ℕ) : ℝ) < 1 :=
      (div_lt_one (by positivity)).mpr (by
        have h1 : (1 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k' + 1)
        simp; linarith)
    let t0 : Set.Icc (0 : ℝ) 1 := ⟨((0 : ℕ) + δ / segLen 0) / ((k' + 1 : ℕ) : ℝ),
      le_of_lt ht0_pos', le_of_lt ht0_lt1'⟩
    exact hclear' t0 ht0_pos' ht0_lt1' ⟨edgePt hub _ _, hpt_G.trans (hsame.symm.trans hpt_q.symm)⟩
  have hG_angle_v : ∀ b : Fin m, G.Adj v b →
      let db := ‖p b - p v‖⁻¹ • (p b - p v)
      0 < dot2 (-uVec ⟨k', by omega⟩) db → cross 0 (-uVec ⟨k', by omega⟩) db ≠ 0 := by
    intro b hvb db hdot hcr
    have hbn : 0 < ‖p b - p v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hvb.ne.symm (hp_vert_inj h)))
    have hdb_dot : dot2 db db = 1 := by
      rw [← norm_sq_E2]; dsimp only [db]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hbn), inv_mul_cancel₀ (ne_of_gt hbn), one_pow]
    have hneg_dot : dot2 (-uVec ⟨k', by omega⟩) (-uVec ⟨k', by omega⟩) = 1 := by
      unfold dot2; simp only [PiLp.neg_apply, mul_neg, neg_mul, neg_neg]
      exact huVec_dot ⟨k', by omega⟩
    have heq : -uVec ⟨k', by omega⟩ = db := unit_eq_of_dot2_pos_cross_zero hneg_dot hdb_dot hdot hcr
    let δ : ℝ := min (segLen ⟨k', by omega⟩) ‖p b - p v‖ / 2
    have hδ_pos : 0 < δ := half_pos (lt_min (hsegLen_pos _) hbn)
    have hs1_pos : 0 < 1 - δ / segLen ⟨k', by omega⟩ := by
      have : δ / segLen ⟨k', by omega⟩ < 1 := (div_lt_one (hsegLen_pos _)).mpr (by
        dsimp only [δ]; linarith [min_le_left (segLen ⟨k', by omega⟩) ‖p b - p v‖, hsegLen_pos ⟨k', by omega⟩])
      linarith
    have hs1_lt1 : 1 - δ / segLen ⟨k', by omega⟩ < 1 := by
      have : 0 < δ / segLen ⟨k', by omega⟩ := div_pos hδ_pos (hsegLen_pos _)
      linarith
    have hs2_lt : δ / ‖p b - p v‖ < 1 := (div_lt_one hbn).mpr (by
      dsimp only [δ]; linarith [min_le_right (segLen ⟨k', by omega⟩) ‖p b - p v‖, hbn])
    have hpt_q := polyline_seg q' ⟨k', by omega⟩ (s := 1 - δ / segLen ⟨k', by omega⟩) (le_of_lt hs1_pos) (le_of_lt hs1_lt1)
    have hpt_G := affineGraphMap_edgePt p hvb (s := δ / ‖p b - p v‖) (le_of_lt (div_pos hδ_pos hbn)) (le_of_lt hs2_lt)
    have hsame : (1 - (1 - δ / segLen ⟨k', by omega⟩)) • q' ⟨k', by omega⟩ +
          (1 - δ / segLen ⟨k', by omega⟩) • q' ⟨k' + 1, by omega⟩ =
        (1 - δ / ‖p b - p v‖) • p v + (δ / ‖p b - p v‖) • p b := by
      have hL : (1 - (1 - δ / segLen ⟨k', by omega⟩)) • q' ⟨k', by omega⟩ +
            (1 - δ / segLen ⟨k', by omega⟩) • q' ⟨k' + 1, by omega⟩ =
          p v + δ • (-uVec ⟨k', by omega⟩) := by
        have h1 : (1 - (1 - δ / segLen ⟨k', by omega⟩)) • q' ⟨k', by omega⟩ +
              (1 - δ / segLen ⟨k', by omega⟩) • q' ⟨k' + 1, by omega⟩ =
            q' ⟨k' + 1, by omega⟩ - (δ / segLen ⟨k', by omega⟩) • dVec ⟨k', by omega⟩ := by
          dsimp only [dVec]; module
        rw [h1, show q' ⟨k' + 1, by omega⟩ = p v from hq'1, hdVec_eq, smul_smul,
          div_mul_cancel₀ _ (ne_of_gt (hsegLen_pos _)), smul_neg, sub_eq_add_neg]
      have hR : (1 - δ / ‖p b - p v‖) • p v + (δ / ‖p b - p v‖) • p b = p v + δ • db := by
        have h1 : (1 - δ / ‖p b - p v‖) • p v + (δ / ‖p b - p v‖) • p b =
            p v + (δ / ‖p b - p v‖) • (p b - p v) := by module
        rw [h1]; dsimp only [db]; rw [smul_smul, div_eq_mul_inv]
      rw [hL, hR, heq]
    have ht0_pos' : 0 < ((k' : ℝ) + (1 - δ / segLen ⟨k', by omega⟩)) / ((k' + 1 : ℕ) : ℝ) :=
      div_pos (by positivity) (by positivity)
    have ht0_lt1' : ((k' : ℝ) + (1 - δ / segLen ⟨k', by omega⟩)) / ((k' + 1 : ℕ) : ℝ) < 1 :=
      (div_lt_one (by positivity)).mpr (by push_cast; linarith)
    let t0 : Set.Icc (0 : ℝ) 1 := ⟨((k' : ℝ) + (1 - δ / segLen ⟨k', by omega⟩)) / ((k' + 1 : ℕ) : ℝ),
      le_of_lt ht0_pos', le_of_lt ht0_lt1'⟩
    exact hclear' t0 ht0_pos' ht0_lt1' ⟨edgePt hvb _ _, hpt_G.trans (hsame.symm.trans hpt_q.symm)⟩
  -- Choose ε > 0 from all 6 bounds
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := exists_pos_lt_all (ι := Fin (k' + 1))
    (fun j => segLen j / (4 * (M * M))) (fun j => div_pos (hsegLen_pos j) (by positivity))
  have hdist_na : ∀ x : {x : Fin (k' + 1) × Fin (k' + 1) // x.1.val + 2 ≤ x.2.val},
      ∃ d : ℝ, 0 < d ∧ ∀ a ∈ S x.1.1, ∀ b ∈ S x.1.2, d ≤ ‖a - b‖ :=
    fun ⟨⟨i, j⟩, hij⟩ => exists_pos_dist_of_disjoint (hS_compact i) (hS_compact j) (hS_disj_nonadj i j hij)
  choose d_na hd_na_pos hd_na using hdist_na
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := exists_pos_lt_all (fun x => d_na x / (2 * M))
    (fun x => div_pos (hd_na_pos x) (by positivity))
  have hdist_v : ∀ x : {x : Fin m × Fin (k' + 1) // ¬ (x.1 = u ∧ x.2.val = 0) ∧ ¬ (x.1 = v ∧ x.2.val = k')},
      ∃ d : ℝ, 0 < d ∧ ∀ y ∈ S x.1.2, d ≤ ‖p x.1.1 - y‖ := by
    rintro ⟨⟨w, j⟩, hnu, hnv⟩
    obtain ⟨d, hdpos, hd⟩ := exists_pos_dist_of_disjoint isCompact_singleton (hS_compact j)
      (Set.disjoint_singleton_left.mpr (hp_not_mem_S w j hnu hnv))
    exact ⟨d, hdpos, fun y hy => hd (p w) rfl y hy⟩
  choose d_v hd_v_pos hd_v using hdist_v
  obtain ⟨ε₃, hε₃_pos, hε₃⟩ := exists_pos_lt_all (fun x => d_v x / M)
    (fun x => div_pos (hd_v_pos x) hM_pos)
  have hdist_e : ∀ x : {x : (Fin m × Fin m) × Fin (k' + 1) //
        G.Adj x.1.1 x.1.2 ∧
        ¬ ((x.1.1 = u ∨ x.1.2 = u) ∧ x.2.val = 0) ∧
        ¬ ((x.1.1 = v ∨ x.1.2 = v) ∧ x.2.val = k')},
      ∃ d : ℝ, 0 < d ∧ ∀ y ∈ closedSeg (p x.1.1.1) (p x.1.1.2), ∀ z ∈ S x.1.2, d ≤ ‖y - z‖ := by
    rintro ⟨⟨⟨a, b⟩, j⟩, hab, hnu, hnv⟩
    exact exists_pos_dist_of_disjoint (isCompact_closedSeg (p a) (p b)) (hS_compact j)
      (hG_edge_disj_S a b j hab hnu hnv)
  choose d_e hd_e_pos hd_e using hdist_e
  obtain ⟨ε₄, hε₄_pos, hε₄⟩ := exists_pos_lt_all (fun x => d_e x / M)
    (fun x => div_pos (hd_e_pos x) hM_pos)
  let fu : {b : Fin m // G.Adj u b ∧ 0 < dot2 (uVec 0) (‖p b - p u‖⁻¹ • (p b - p u))} → ℝ :=
    fun x =>
      let db := ‖p x.1 - p u‖⁻¹ • (p x.1 - p u)
      (segLen 0 * |cross 0 (uVec 0) db|) / (2 * dot2 (uVec 0) db)
  obtain ⟨ε₅, hε₅_pos, hε₅⟩ := exists_pos_lt_all fu fun x =>
    div_pos (mul_pos (hsegLen_pos 0) (abs_pos.mpr (hG_angle_u x.1 x.2.1 x.2.2))) (by linarith [x.2.2])
  let fv : {b : Fin m // G.Adj v b ∧ 0 < dot2 (-uVec ⟨k', by omega⟩) (‖p b - p v‖⁻¹ • (p b - p v))} → ℝ :=
    fun x =>
      let db := ‖p x.1 - p v‖⁻¹ • (p x.1 - p v)
      (segLen ⟨k', by omega⟩ * |cross 0 (-uVec ⟨k', by omega⟩) db|) / (2 * dot2 (-uVec ⟨k', by omega⟩) db)
  obtain ⟨ε₆, hε₆_pos, hε₆⟩ := exists_pos_lt_all fv fun x =>
    div_pos (mul_pos (hsegLen_pos _) (abs_pos.mpr (hG_angle_v x.1 x.2.1 x.2.2))) (by linarith [x.2.2])
  let ε : ℝ := min ε₁ (min ε₂ (min ε₃ (min ε₄ (min ε₅ ε₆))))
  have hε_pos : 0 < ε := lt_min hε₁_pos (lt_min hε₂_pos (lt_min hε₃_pos (lt_min hε₄_pos (lt_min hε₅_pos hε₆_pos))))
  have hε_le1 : ε ≤ ε₁ := min_le_left _ _
  have hε_le2 : ε ≤ ε₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le3 : ε ≤ ε₃ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_le4 : ε ≤ ε₄ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_le5 : ε ≤ ε₅ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hε_le6 : ε ≤ ε₆ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hε_M2 : ∀ j : Fin (k' + 1), ε * (M * M) < segLen j / 4 := fun j => by
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (M * M))).mp (lt_of_le_of_lt hε_le1 (hε₁ j))
    linarith
  refine ⟨⟨segLen, hsegLen_pos, uVec, huVec_norm, huVec_dot, hdVec_eq, miterVec,
    hcross_u_miter_prev, hcross_u_miter_next, M, hM_ge1, hmiter_le_M, ε, hε_pos,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i₁ i₂ j
    have h1 : |cross 0 (miterVec i₁) (miterVec i₂)| ≤ M * M :=
      le_trans (cross_abs_le_mul_norm _ _) (mul_le_mul (hmiter_le_M i₁) (hmiter_le_M i₂) (norm_nonneg _) (le_of_lt hM_pos))
    nlinarith [hε_M2 j]
  · intro i j₁ j₂
    have h1 : |dot2 (uVec j₁) (miterVec i)| ≤ M := by
      calc |dot2 (uVec j₁) (miterVec i)| ≤ ‖uVec j₁‖ * ‖miterVec i‖ := dot2_abs_le_mul_norm _ _
        _ = ‖miterVec i‖ := by rw [huVec_norm, one_mul]
        _ ≤ M := hmiter_le_M i
    have hMle : M ≤ M * M := by nlinarith
    nlinarith [hε_M2 j₂]
  · intro j₁ j₂ hj x hx y hy
    have h1 := lt_of_le_of_lt hε_le2 (hε₂ ⟨(j₁, j₂), hj⟩)
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp h1
    have h3 := hd_na ⟨(j₁, j₂), hj⟩ x hx y hy
    linarith
  · intro w j hnu hnv y hy
    have h1 := lt_of_le_of_lt hε_le3 (hε₃ ⟨(w, j), hnu, hnv⟩)
    have h2 := (lt_div_iff₀ hM_pos).mp h1
    have h3 := hd_v ⟨(w, j), hnu, hnv⟩ y hy
    linarith
  · intro a b j hab hnu hnv y hy z hz
    have h1 := lt_of_le_of_lt hε_le4 (hε₄ ⟨((a, b), j), hab, hnu, hnv⟩)
    have h2 := (lt_div_iff₀ hM_pos).mp h1
    have h3 := hd_e ⟨((a, b), j), hab, hnu, hnv⟩ y hy z hz
    linarith
  · intro b hub db hdot
    have h1 := lt_of_le_of_lt hε_le5 (hε₅ ⟨b, hub, hdot⟩)
    have h2 := (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * dot2 (uVec 0) db)).mp h1
    linarith
  · intro b hvb db hdot
    have h1 := lt_of_le_of_lt hε_le6 (hε₆ ⟨b, hvb, hdot⟩)
    have h2 := (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * dot2 (-uVec ⟨k', by omega⟩) db)).mp h1
    linarith

/-! Section 5: Base Point Set, Edge Set, Emptiness, and Good-Edge Proof -/

private noncomputable def Lpt {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q') (i : Fin k') : E2 :=
  q' ⟨i.val + 1, by omega⟩ + cd.ε • cd.miterVec i

private noncomputable def Rpt {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q') (i : Fin k') : E2 :=
  q' ⟨i.val + 1, by omega⟩ - cd.ε • cd.miterVec i

private noncomputable def pBase {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q') :
    Fin (m + 2 * k' + 0 + k') → E2 := fun w =>
  if h1 : w.val < m then p ⟨w.val, h1⟩
  else if h2 : w.val < m + k' then Lpt cd ⟨w.val - m, by omega⟩
  else if h3 : w.val < m + 2 * k' then Rpt cd ⟨w.val - (m + k'), by omega⟩
  else q' ⟨w.val - (m + 2 * k') + 1, by omega⟩

private abbrev cQ {m k' : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin (m + 2 * k' + 0 + k') :=
  polyVert (extra := 0) u v i

private abbrev cL {m k' : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin (m + 2 * k' + 0 + k') :=
  topBdry (extra := 0) u v i

private abbrev cR {m k' : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin (m + 2 * k' + 0 + k') :=
  botBdry (extra := 0) u v i

private def triEdges {n : ℕ} (a b c : Fin n) : Finset (Finset (Fin n)) :=
  {{a, b}, {b, c}, {c, a}}

private noncomputable def E_G_base {m k' : ℕ} (G : SimpleGraph (Fin m)) :
    Finset (Finset (Fin (m + 2 * k' + 0 + k'))) :=
  ((Finset.univ.product Finset.univ).filter (fun ab : Fin m × Fin m => G.Adj ab.1 ab.2)).image
    (fun ab => ({⟨ab.1.val, by omega⟩, ⟨ab.2.val, by omega⟩} : Finset _))

private noncomputable def E_corr_base {m k' : ℕ} (u v : Fin m) :
    Finset (Finset (Fin (m + 2 * k' + 0 + k'))) :=
  Finset.univ.biUnion fun i : Fin k' =>
    let Qi := cQ (k' := k') u v ⟨i.val, by omega⟩
    let Qi1 := cQ (k' := k') u v ⟨i.val + 1, by omega⟩
    let Li1 := cL (k' := k') u v ⟨i.val + 1, by omega⟩
    let Li2 := cL (k' := k') u v ⟨i.val + 2, by omega⟩
    let Ri1 := cR (k' := k') u v ⟨i.val + 1, by omega⟩
    let Ri2 := cR (k' := k') u v ⟨i.val + 2, by omega⟩
    triEdges Qi Qi1 Li1 ∪ triEdges Qi1 Li2 Li1 ∪ triEdges Qi1 Qi Ri1 ∪ triEdges Qi1 Ri1 Ri2

private noncomputable def EBase {m k' : ℕ} (G : SimpleGraph (Fin m)) (u v : Fin m) :
    Finset (Finset (Fin (m + 2 * k' + 0 + k'))) :=
  E_G_base (k' := k') G ∪ E_corr_base (k' := k') u v

private lemma pBase_G {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q') (w : Fin m) :
    pBase cd ⟨w.val, by omega⟩ = p w := by
  dsimp only [pBase]; rw [dif_pos w.isLt]

private lemma pBase_Q {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q')
    (hq'0 : q' 0 = p u) (hq'1 : q' (Fin.last (k' + 1)) = p v) (i : Fin (k' + 2)) :
    pBase cd (cQ u v i) = q' i := by
  dsimp only [cQ, polyVert]
  split_ifs with h0 hk0
  · rw [pBase_G]; exact hq'0.symm.trans (congrArg q' (Fin.ext h0.symm))
  · rw [pBase_G]; exact hq'1.symm.trans (congrArg q' (Fin.ext (by dsimp [Fin.last]; omega)))
  · dsimp only [pBase]
    rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
    congr 1; ext; dsimp; omega

private lemma pBase_L_mid {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q') (i : Fin k') :
    pBase cd (cL u v ⟨i.val + 1, by omega⟩) = Lpt cd i := by
  have h1 : cL (k' := k') u v ⟨i.val + 1, by omega⟩ = ⟨m + i.val, by omega⟩ := by
    dsimp only [cL, topBdry]; rw [dif_neg (by omega), dif_neg (by omega)]
    exact Fin.ext rfl
  rw [h1]; dsimp only [pBase]
  rw [dif_neg (by omega), dif_pos (by omega)]
  exact congrArg (Lpt cd) (Fin.ext (by dsimp; omega))

private lemma pBase_R_mid {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q') (i : Fin k') :
    pBase cd (cR u v ⟨i.val + 1, by omega⟩) = Rpt cd i := by
  have h1 : cR (k' := k') u v ⟨i.val + 1, by omega⟩ = ⟨m + k' + i.val, by omega⟩ := by
    dsimp only [cR, botBdry]; rw [dif_neg (by omega), dif_neg (by omega)]
    exact Fin.ext rfl
  rw [h1]; dsimp only [pBase]
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  exact congrArg (Rpt cd) (Fin.ext (by dsimp; omega))

private lemma pBase_L_zero {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q') (hq'0 : q' 0 = p u) :
    pBase cd (cL u v ⟨0, by omega⟩) = q' 0 := by
  dsimp only [cL, topBdry]; rw [dif_pos rfl, pBase_G, hq'0]

private lemma pBase_R_zero {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q') (hq'0 : q' 0 = p u) :
    pBase cd (cR u v ⟨0, by omega⟩) = q' 0 := by
  dsimp only [cR, botBdry]; rw [dif_pos rfl, pBase_G, hq'0]

private lemma pBase_L_last {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q') (hq'1 : q' (Fin.last (k' + 1)) = p v) :
    pBase cd (cL u v ⟨k' + 1, by omega⟩) = q' ⟨k' + 1, by omega⟩ := by
  dsimp only [cL, topBdry]; rw [dif_neg (by omega), dif_pos rfl, pBase_G]; exact hq'1.symm

private lemma pBase_R_last {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q') (hq'1 : q' (Fin.last (k' + 1)) = p v) :
    pBase cd (cR u v ⟨k' + 1, by omega⟩) = q' ⟨k' + 1, by omega⟩ := by
  dsimp only [cR, botBdry]; rw [dif_neg (by omega), dif_pos rfl, pBase_G]; exact hq'1.symm

private lemma norm_Lpt_sub_q {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q') (i : Fin k') :
    ‖Lpt cd i - q' ⟨i.val + 1, by omega⟩‖ ≤ cd.M * cd.ε := by
  dsimp only [Lpt]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos cd.hε_pos]
  nlinarith [cd.hmiter_le_M i, cd.hε_pos]

private lemma norm_Rpt_sub_q {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q') (i : Fin k') :
    ‖Rpt cd i - q' ⟨i.val + 1, by omega⟩‖ ≤ cd.M * cd.ε := by
  dsimp only [Rpt]; rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos cd.hε_pos]
  nlinarith [cd.hmiter_le_M i, cd.hε_pos]

/-- Distance from any vertex of cell `j` to segment `S j`. -/
private lemma cell_vert_dist_S {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q')
    (hq'0 : q' 0 = p u) (hq'1 : q' (Fin.last (k' + 1)) = p v) (j : Fin (k' + 1)) :
    (∃ z' ∈ closedSeg (q' ⟨j.val, by omega⟩) (q' ⟨j.val + 1, by omega⟩),
      ‖pBase cd (cQ u v ⟨j.val, by omega⟩) - z'‖ ≤ cd.M * cd.ε) ∧
    (∃ z' ∈ closedSeg (q' ⟨j.val, by omega⟩) (q' ⟨j.val + 1, by omega⟩),
      ‖pBase cd (cQ u v ⟨j.val + 1, by omega⟩) - z'‖ ≤ cd.M * cd.ε) ∧
    (∃ z' ∈ closedSeg (q' ⟨j.val, by omega⟩) (q' ⟨j.val + 1, by omega⟩),
      ‖pBase cd (cL u v ⟨j.val, by omega⟩) - z'‖ ≤ cd.M * cd.ε) ∧
    (∃ z' ∈ closedSeg (q' ⟨j.val, by omega⟩) (q' ⟨j.val + 1, by omega⟩),
      ‖pBase cd (cL u v ⟨j.val + 1, by omega⟩) - z'‖ ≤ cd.M * cd.ε) ∧
    (∃ z' ∈ closedSeg (q' ⟨j.val, by omega⟩) (q' ⟨j.val + 1, by omega⟩),
      ‖pBase cd (cR u v ⟨j.val, by omega⟩) - z'‖ ≤ cd.M * cd.ε) ∧
    (∃ z' ∈ closedSeg (q' ⟨j.val, by omega⟩) (q' ⟨j.val + 1, by omega⟩),
      ‖pBase cd (cR u v ⟨j.val + 1, by omega⟩) - z'‖ ≤ cd.M * cd.ε) := by
  have hMe : 0 ≤ cd.M * cd.ε := mul_nonneg (by linarith [cd.hM_ge1]) (le_of_lt cd.hε_pos)
  refine ⟨⟨_, left_mem_closedSeg _ _, by rw [pBase_Q cd hq'0 hq'1, sub_self, norm_zero]; exact hMe⟩,
    ⟨_, right_mem_closedSeg _ _, by rw [pBase_Q cd hq'0 hq'1, sub_self, norm_zero]; exact hMe⟩,
    ?_, ?_, ?_, ?_⟩
  · by_cases hj0 : j.val = 0
    · refine ⟨_, left_mem_closedSeg _ _, ?_⟩
      have hfin : (⟨j.val, by omega⟩ : Fin (k' + 2)) = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hfin, pBase_L_zero cd hq'0, show (⟨0, by omega⟩ : Fin (k' + 2)) = 0 from rfl, sub_self, norm_zero]; exact hMe
    · refine ⟨_, left_mem_closedSeg _ _, ?_⟩
      have hfin : (⟨j.val, by omega⟩ : Fin (k' + 2)) = ⟨(j.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin, pBase_L_mid cd ⟨j.val - 1, by omega⟩]
      exact norm_Lpt_sub_q cd ⟨j.val - 1, by omega⟩
  · by_cases hjk : j.val = k'
    · refine ⟨_, right_mem_closedSeg _ _, ?_⟩
      have hfin : (⟨j.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨k' + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin, pBase_L_last cd hq'1, sub_self, norm_zero]; exact hMe
    · refine ⟨_, right_mem_closedSeg _ _, ?_⟩
      rw [pBase_L_mid cd ⟨j.val, by omega⟩]
      exact norm_Lpt_sub_q cd ⟨j.val, by omega⟩
  · by_cases hj0 : j.val = 0
    · refine ⟨_, left_mem_closedSeg _ _, ?_⟩
      have hfin : (⟨j.val, by omega⟩ : Fin (k' + 2)) = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hfin, pBase_R_zero cd hq'0, show (⟨0, by omega⟩ : Fin (k' + 2)) = 0 from rfl, sub_self, norm_zero]; exact hMe
    · refine ⟨_, left_mem_closedSeg _ _, ?_⟩
      have hfin : (⟨j.val, by omega⟩ : Fin (k' + 2)) = ⟨(j.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin, pBase_R_mid cd ⟨j.val - 1, by omega⟩]
      exact norm_Rpt_sub_q cd ⟨j.val - 1, by omega⟩
  · by_cases hjk : j.val = k'
    · refine ⟨_, right_mem_closedSeg _ _, ?_⟩
      have hfin : (⟨j.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨k' + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin, pBase_R_last cd hq'1, sub_self, norm_zero]; exact hMe
    · refine ⟨_, right_mem_closedSeg _ _, ?_⟩
      rw [pBase_R_mid cd ⟨j.val, by omega⟩]
      exact norm_Rpt_sub_q cd ⟨j.val, by omega⟩

/-- Key cross-product and functional sign identities for the corridor geometry. -/
private def lineFn {k' : ℕ} (q' : Fin (k' + 2) → E2) (j : Fin (k' + 1)) (x : E2) : ℝ :=
  affCross (q' ⟨j.val, by omega⟩) (q' ⟨j.val + 1, by omega⟩ - q' ⟨j.val, by omega⟩) x

private def miterFn {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q') (i : Fin k') (x : E2) : ℝ :=
  affCross (q' ⟨i.val + 1, by omega⟩) (cd.miterVec i) x

private lemma lineFn_q0 {k' : ℕ} (q' : Fin (k' + 2) → E2) (j : Fin (k' + 1)) :
    lineFn q' j (q' ⟨j.val, by omega⟩) = 0 := by
  unfold lineFn affCross; simp [cross_zero_right]

private lemma lineFn_q1 {k' : ℕ} (q' : Fin (k' + 2) → E2) (j : Fin (k' + 1)) :
    lineFn q' j (q' ⟨j.val + 1, by omega⟩) = 0 := by
  unfold lineFn affCross; exact cross_zero_self _

private lemma lineFn_L1 {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q') (i : Fin k') :
    lineFn q' ⟨i.val, by omega⟩ (Lpt cd i) = cd.ε * cd.segLen ⟨i.val, by omega⟩ := by
  unfold lineFn affCross Lpt
  rw [add_sub_right_comm, cross_zero_add_right, cross_zero_self, zero_add, cross_zero_smul_right,
    cd.hdVec ⟨i.val, by omega⟩, cross_zero_smul_left, cd.hcross_prev i]
  ring

private lemma lineFn_R1 {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q') (i : Fin k') :
    lineFn q' ⟨i.val, by omega⟩ (Rpt cd i) = -(cd.ε * cd.segLen ⟨i.val, by omega⟩) := by
  unfold lineFn affCross Rpt
  rw [sub_right_comm, cross_zero_sub_right, cross_zero_self, zero_sub, cross_zero_smul_right,
    cd.hdVec ⟨i.val, by omega⟩, cross_zero_smul_left, cd.hcross_prev i]
  ring

private lemma lineFn_L0 {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q') (i : Fin k') :
    lineFn q' ⟨i.val + 1, by omega⟩ (Lpt cd i) = cd.ε * cd.segLen ⟨i.val + 1, by omega⟩ := by
  unfold lineFn affCross Lpt
  rw [add_sub_cancel_left, cross_zero_smul_right, cd.hdVec ⟨i.val + 1, by omega⟩,
    cross_zero_smul_left, cd.hcross_next i]
  ring

private lemma lineFn_R0 {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q') (i : Fin k') :
    lineFn q' ⟨i.val + 1, by omega⟩ (Rpt cd i) = -(cd.ε * cd.segLen ⟨i.val + 1, by omega⟩) := by
  unfold lineFn affCross Rpt
  rw [sub_sub_cancel_left, cross_zero_neg_right, cross_zero_smul_right, cd.hdVec ⟨i.val + 1, by omega⟩,
    cross_zero_smul_left, cd.hcross_next i]
  ring

private lemma miterFn_zero_at_bend {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q') (i : Fin k') :
    miterFn cd i (q' ⟨i.val + 1, by omega⟩) = 0 ∧
    miterFn cd i (Lpt cd i) = 0 ∧
    miterFn cd i (Rpt cd i) = 0 := by
  refine ⟨by unfold miterFn affCross; simp [cross_zero_right], ?_, ?_⟩
  · unfold miterFn affCross Lpt
    rw [add_sub_cancel_left, cross_zero_smul_right, cross_zero_self, mul_zero]
  · unfold miterFn affCross Rpt
    rw [sub_sub_cancel_left, cross_zero_neg_right, cross_zero_smul_right, cross_zero_self, mul_zero, neg_zero]

private lemma miterFn_pos_left {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q')
    (hq'0 : q' 0 = p u) (i : Fin k') :
    0 < miterFn cd i (pBase cd (cQ u v ⟨i.val, by omega⟩)) ∧
    0 < miterFn cd i (pBase cd (cL u v ⟨i.val, by omega⟩)) ∧
    0 < miterFn cd i (pBase cd (cR u v ⟨i.val, by omega⟩)) := by
  have hQ : miterFn cd i (q' ⟨i.val, by omega⟩) = cd.segLen ⟨i.val, by omega⟩ := by
    unfold miterFn affCross
    have hsub : q' ⟨i.val, by omega⟩ - q' ⟨i.val + 1, by omega⟩ =
        -(q' ⟨i.val + 1, by omega⟩ - q' ⟨i.val, by omega⟩) := by abel
    rw [hsub, cross_zero_neg_right, cross_zero_swap, neg_neg, cd.hdVec ⟨i.val, by omega⟩,
      cross_zero_smul_left, cd.hcross_prev i, mul_one]
  have hQ_pos : 0 < miterFn cd i (q' ⟨i.val, by omega⟩) := hQ ▸ cd.hsegLen_pos _
  have hq0_eq : pBase cd (cQ u v ⟨i.val, by omega⟩) = q' ⟨i.val, by omega⟩ := by
    dsimp only [cQ, polyVert]
    by_cases hi0 : i.val = 0
    · rw [dif_pos hi0, pBase_G]; exact hq'0.symm.trans (congrArg q' (Fin.ext hi0.symm))
    · rw [dif_neg hi0, dif_neg (by omega)]
      dsimp only [pBase]
      rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
      congr 1; ext; dsimp; omega
  refine ⟨hq0_eq ▸ hQ_pos, ?_, ?_⟩
  · by_cases hi0 : i.val = 0
    · have hfin : (⟨i.val, by omega⟩ : Fin (k' + 2)) = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hfin, pBase_L_zero cd hq'0]
      have hfin0 : (⟨i.val, by omega⟩ : Fin (k' + 2)) = 0 := Fin.ext hi0
      rw [← hfin0]; exact hQ_pos
    · have hfin : (⟨i.val, by omega⟩ : Fin (k' + 2)) = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin, pBase_L_mid cd ⟨i.val - 1, by omega⟩]
      unfold miterFn affCross Lpt
      have hsub : q' ⟨i.val - 1 + 1, by omega⟩ + cd.ε • cd.miterVec ⟨i.val - 1, by omega⟩ -
            q' ⟨i.val + 1, by omega⟩ =
          (q' ⟨i.val, by omega⟩ - q' ⟨i.val + 1, by omega⟩) + cd.ε • cd.miterVec ⟨i.val - 1, by omega⟩ := by
        have : (⟨i.val - 1 + 1, by omega⟩ : Fin (k' + 2)) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this]; abel
      rw [hsub, cross_zero_add_right, cross_zero_smul_right]
      have h1 : cross 0 (cd.miterVec i) (q' ⟨i.val, by omega⟩ - q' ⟨i.val + 1, by omega⟩) =
          cd.segLen ⟨i.val, by omega⟩ := hQ
      rw [h1]
      have hbd := cd.hε_cross_miter i ⟨i.val - 1, by omega⟩ ⟨i.val, by omega⟩
      have habs : -|cross 0 (cd.miterVec i) (cd.miterVec ⟨i.val - 1, by omega⟩)| ≤
          cross 0 (cd.miterVec i) (cd.miterVec ⟨i.val - 1, by omega⟩) := neg_abs_le _
      nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨i.val, by omega⟩]
  · by_cases hi0 : i.val = 0
    · have hfin : (⟨i.val, by omega⟩ : Fin (k' + 2)) = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hfin, pBase_R_zero cd hq'0]
      have hfin0 : (⟨i.val, by omega⟩ : Fin (k' + 2)) = 0 := Fin.ext hi0
      rw [← hfin0]; exact hQ_pos
    · have hfin : (⟨i.val, by omega⟩ : Fin (k' + 2)) = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin, pBase_R_mid cd ⟨i.val - 1, by omega⟩]
      unfold miterFn affCross Rpt
      have hsub : q' ⟨i.val - 1 + 1, by omega⟩ - cd.ε • cd.miterVec ⟨i.val - 1, by omega⟩ -
            q' ⟨i.val + 1, by omega⟩ =
          (q' ⟨i.val, by omega⟩ - q' ⟨i.val + 1, by omega⟩) - cd.ε • cd.miterVec ⟨i.val - 1, by omega⟩ := by
        have : (⟨i.val - 1 + 1, by omega⟩ : Fin (k' + 2)) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this]; abel
      rw [hsub, cross_zero_sub_right, cross_zero_smul_right]
      have h1 : cross 0 (cd.miterVec i) (q' ⟨i.val, by omega⟩ - q' ⟨i.val + 1, by omega⟩) =
          cd.segLen ⟨i.val, by omega⟩ := hQ
      rw [h1]
      have hbd := cd.hε_cross_miter i ⟨i.val - 1, by omega⟩ ⟨i.val, by omega⟩
      have habs : cross 0 (cd.miterVec i) (cd.miterVec ⟨i.val - 1, by omega⟩) ≤
          |cross 0 (cd.miterVec i) (cd.miterVec ⟨i.val - 1, by omega⟩)| := le_abs_self _
      nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨i.val, by omega⟩]

private lemma miterFn_neg_right {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q')
    (hq'1 : q' (Fin.last (k' + 1)) = p v) (i : Fin k') :
    miterFn cd i (pBase cd (cQ u v ⟨i.val + 2, by omega⟩)) < 0 ∧
    miterFn cd i (pBase cd (cL u v ⟨i.val + 2, by omega⟩)) < 0 ∧
    miterFn cd i (pBase cd (cR u v ⟨i.val + 2, by omega⟩)) < 0 := by
  have hQ : miterFn cd i (q' ⟨i.val + 2, by omega⟩) = -cd.segLen ⟨i.val + 1, by omega⟩ := by
    unfold miterFn affCross
    rw [cross_zero_swap, cd.hdVec ⟨i.val + 1, by omega⟩, cross_zero_smul_left, cd.hcross_next i, mul_one]
  have hQ_neg : miterFn cd i (q' ⟨i.val + 2, by omega⟩) < 0 := by
    rw [hQ]; linarith [cd.hsegLen_pos ⟨i.val + 1, by omega⟩]
  have hq2_eq : pBase cd (cQ u v ⟨i.val + 2, by omega⟩) = q' ⟨i.val + 2, by omega⟩ := by
    dsimp only [cQ, polyVert]
    by_cases hik : i.val + 2 = k' + 1
    · rw [dif_neg (by omega), dif_pos hik, pBase_G]
      exact hq'1.symm.trans (congrArg q' (Fin.ext (by dsimp [Fin.last]; omega)))
    · rw [dif_neg (by omega), dif_neg hik]
      dsimp only [pBase]
      rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
      congr 1; ext; dsimp; omega
  refine ⟨hq2_eq ▸ hQ_neg, ?_, ?_⟩
  · by_cases hik : i.val + 2 = k' + 1
    · have hfin : (⟨i.val + 2, by omega⟩ : Fin (k' + 2)) = ⟨k' + 1, by omega⟩ := Fin.ext hik
      rw [hfin, pBase_L_last cd hq'1]; exact hfin ▸ hQ_neg
    · have hfin : (⟨i.val + 2, by omega⟩ : Fin (k' + 2)) = ⟨(i.val + 1) + 1, by omega⟩ := Fin.ext rfl
      rw [hfin, pBase_L_mid cd ⟨i.val + 1, by omega⟩]
      unfold miterFn affCross Lpt
      have hsub : q' ⟨i.val + 1 + 1, by omega⟩ + cd.ε • cd.miterVec ⟨i.val + 1, by omega⟩ -
            q' ⟨i.val + 1, by omega⟩ =
          (q' ⟨i.val + 2, by omega⟩ - q' ⟨i.val + 1, by omega⟩) + cd.ε • cd.miterVec ⟨i.val + 1, by omega⟩ := by abel
      rw [hsub, cross_zero_add_right, cross_zero_smul_right]
      have h1 : cross 0 (cd.miterVec i) (q' ⟨i.val + 2, by omega⟩ - q' ⟨i.val + 1, by omega⟩) =
          -cd.segLen ⟨i.val + 1, by omega⟩ := hQ
      rw [h1]
      have hbd := cd.hε_cross_miter i ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩
      have habs : cross 0 (cd.miterVec i) (cd.miterVec ⟨i.val + 1, by omega⟩) ≤
          |cross 0 (cd.miterVec i) (cd.miterVec ⟨i.val + 1, by omega⟩)| := le_abs_self _
      nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨i.val + 1, by omega⟩]
  · by_cases hik : i.val + 2 = k' + 1
    · have hfin : (⟨i.val + 2, by omega⟩ : Fin (k' + 2)) = ⟨k' + 1, by omega⟩ := Fin.ext hik
      rw [hfin, pBase_R_last cd hq'1]; exact hfin ▸ hQ_neg
    · have hfin : (⟨i.val + 2, by omega⟩ : Fin (k' + 2)) = ⟨(i.val + 1) + 1, by omega⟩ := Fin.ext rfl
      rw [hfin, pBase_R_mid cd ⟨i.val + 1, by omega⟩]
      unfold miterFn affCross Rpt
      have hsub : q' ⟨i.val + 1 + 1, by omega⟩ - cd.ε • cd.miterVec ⟨i.val + 1, by omega⟩ -
            q' ⟨i.val + 1, by omega⟩ =
          (q' ⟨i.val + 2, by omega⟩ - q' ⟨i.val + 1, by omega⟩) - cd.ε • cd.miterVec ⟨i.val + 1, by omega⟩ := by abel
      rw [hsub, cross_zero_sub_right, cross_zero_smul_right]
      have h1 : cross 0 (cd.miterVec i) (q' ⟨i.val + 2, by omega⟩ - q' ⟨i.val + 1, by omega⟩) =
          -cd.segLen ⟨i.val + 1, by omega⟩ := hQ
      rw [h1]
      have hbd := cd.hε_cross_miter i ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩
      have habs : -|cross 0 (cd.miterVec i) (cd.miterVec ⟨i.val + 1, by omega⟩)| ≤
          cross 0 (cd.miterVec i) (cd.miterVec ⟨i.val + 1, by omega⟩) := neg_abs_le _
      nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨i.val + 1, by omega⟩]

/-- Positive cross products for all 4 corridor triangles at index `i : Fin k'`. -/
private lemma corridor_tris_pos {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q')
    (hq'0 : q' 0 = p u) (hq'1 : q' (Fin.last (k' + 1)) = p v) (i : Fin k') :
    let Qi := cQ (k' := k') u v ⟨i.val, by omega⟩
    let Qi1 := cQ (k' := k') u v ⟨i.val + 1, by omega⟩
    let Li1 := cL (k' := k') u v ⟨i.val + 1, by omega⟩
    let Li2 := cL (k' := k') u v ⟨i.val + 2, by omega⟩
    let Ri1 := cR (k' := k') u v ⟨i.val + 1, by omega⟩
    let Ri2 := cR (k' := k') u v ⟨i.val + 2, by omega⟩
    0 < cross (pBase cd Qi) (pBase cd Qi1) (pBase cd Li1) ∧
    0 < cross (pBase cd Qi1) (pBase cd Li2) (pBase cd Li1) ∧
    0 < cross (pBase cd Qi1) (pBase cd Qi) (pBase cd Ri1) ∧
    0 < cross (pBase cd Qi1) (pBase cd Ri1) (pBase cd Ri2) := by
  dsimp only
  rw [pBase_Q cd hq'0 hq'1, pBase_Q cd hq'0 hq'1, pBase_L_mid cd i, pBase_R_mid cd i]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : cross (q' ⟨i.val, by omega⟩) (q' ⟨i.val + 1, by omega⟩) (Lpt cd i) =
        lineFn q' ⟨i.val, by omega⟩ (Lpt cd i) := cross_eq_zero_sub _ _ _
    rw [h, lineFn_L1 cd i]
    exact mul_pos cd.hε_pos (cd.hsegLen_pos _)
  · by_cases hik : i.val + 2 = k' + 1
    · have hfin : (⟨i.val + 2, by omega⟩ : Fin (k' + 2)) = ⟨k' + 1, by omega⟩ := Fin.ext hik
      rw [hfin, pBase_L_last cd hq'1]
      have h : cross (q' ⟨i.val + 1, by omega⟩) (q' ⟨k' + 1, by omega⟩) (Lpt cd i) =
          lineFn q' ⟨i.val + 1, by omega⟩ (Lpt cd i) := by
        have h2 : (⟨k' + 1, by omega⟩ : Fin (k' + 2)) = ⟨i.val + 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h2]; exact cross_eq_zero_sub _ _ _
      rw [h, lineFn_L0 cd i]
      exact mul_pos cd.hε_pos (cd.hsegLen_pos _)
    · rw [pBase_L_mid cd ⟨i.val + 1, by omega⟩, cross_eq_zero_sub]
      unfold Lpt
      have hsub1 : q' ⟨i.val + 1 + 1, by omega⟩ + cd.ε • cd.miterVec ⟨i.val + 1, by omega⟩ -
            q' ⟨i.val + 1, by omega⟩ =
          (q' ⟨i.val + 2, by omega⟩ - q' ⟨i.val + 1, by omega⟩) + cd.ε • cd.miterVec ⟨i.val + 1, by omega⟩ := by abel
      rw [hsub1, add_sub_cancel_left, cross_zero_swap, cross_zero_add_right,
        cross_zero_smul_left, cross_zero_smul_right, cross_zero_smul_left,
        cross_zero_swap (cd.miterVec i), cd.hdVec ⟨i.val + 1, by omega⟩,
        cross_zero_smul_left, cd.hcross_next i]
      have hbd := cd.hε_cross_miter i ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩
      have habs : cross 0 (cd.miterVec i) (cd.miterVec ⟨i.val + 1, by omega⟩) ≤
          |cross 0 (cd.miterVec i) (cd.miterVec ⟨i.val + 1, by omega⟩)| := le_abs_self _
      have hinner : 0 < cd.segLen ⟨i.val + 1, by omega⟩ -
          cd.ε * cross 0 (cd.miterVec i) (cd.miterVec ⟨i.val + 1, by omega⟩) := by
        nlinarith [cd.hsegLen_pos ⟨i.val + 1, by omega⟩, cd.hε_pos]
      have hring : -(cd.ε * -(cd.segLen ⟨i.val + 1, by omega⟩ * 1) +
          cd.ε * (cd.ε * cross 0 (cd.miterVec i) (cd.miterVec ⟨i.val + 1, by omega⟩))) =
          cd.ε * (cd.segLen ⟨i.val + 1, by omega⟩ -
            cd.ε * cross 0 (cd.miterVec i) (cd.miterVec ⟨i.val + 1, by omega⟩)) := by ring
      rw [hring]; exact mul_pos cd.hε_pos hinner
  · have hswap : cross (q' ⟨i.val + 1, by omega⟩) (q' ⟨i.val, by omega⟩) (Rpt cd i) =
        -cross (q' ⟨i.val, by omega⟩) (q' ⟨i.val + 1, by omega⟩) (Rpt cd i) := by unfold cross; ring
    have h : cross (q' ⟨i.val, by omega⟩) (q' ⟨i.val + 1, by omega⟩) (Rpt cd i) =
        lineFn q' ⟨i.val, by omega⟩ (Rpt cd i) := cross_eq_zero_sub _ _ _
    rw [hswap, h, lineFn_R1 cd i]
    nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨i.val, by omega⟩]
  · by_cases hik : i.val + 2 = k' + 1
    · have hfin : (⟨i.val + 2, by omega⟩ : Fin (k' + 2)) = ⟨k' + 1, by omega⟩ := Fin.ext hik
      rw [hfin, pBase_R_last cd hq'1, cross_swap23]
      have h : cross (q' ⟨i.val + 1, by omega⟩) (q' ⟨k' + 1, by omega⟩) (Rpt cd i) =
          lineFn q' ⟨i.val + 1, by omega⟩ (Rpt cd i) := by
        have h2 : (⟨k' + 1, by omega⟩ : Fin (k' + 2)) = ⟨i.val + 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h2]; exact cross_eq_zero_sub _ _ _
      rw [h, lineFn_R0 cd i]
      nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨i.val + 1, by omega⟩]
    · rw [pBase_R_mid cd ⟨i.val + 1, by omega⟩, cross_eq_zero_sub]
      unfold Rpt
      have hsub2 : q' ⟨i.val + 1 + 1, by omega⟩ - cd.ε • cd.miterVec ⟨i.val + 1, by omega⟩ -
            q' ⟨i.val + 1, by omega⟩ =
          (q' ⟨i.val + 2, by omega⟩ - q' ⟨i.val + 1, by omega⟩) - cd.ε • cd.miterVec ⟨i.val + 1, by omega⟩ := by abel
      rw [sub_sub_cancel_left, hsub2, cross_zero_neg_left, cross_zero_smul_left,
        cross_zero_sub_right, cross_zero_smul_right, cross_zero_swap (cd.miterVec i),
        cd.hdVec ⟨i.val + 1, by omega⟩, cross_zero_smul_left, cd.hcross_next i]
      have hbd := cd.hε_cross_miter i ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩
      have habs : -|cross 0 (cd.miterVec i) (cd.miterVec ⟨i.val + 1, by omega⟩)| ≤
          cross 0 (cd.miterVec i) (cd.miterVec ⟨i.val + 1, by omega⟩) := neg_abs_le _
      have hinner : 0 < cd.segLen ⟨i.val + 1, by omega⟩ +
          cd.ε * cross 0 (cd.miterVec i) (cd.miterVec ⟨i.val + 1, by omega⟩) := by
        nlinarith [cd.hsegLen_pos ⟨i.val + 1, by omega⟩, cd.hε_pos]
      have hring : -(cd.ε * (-(cd.segLen ⟨i.val + 1, by omega⟩ * 1) -
          cd.ε * cross 0 (cd.miterVec i) (cd.miterVec ⟨i.val + 1, by omega⟩))) =
          cd.ε * (cd.segLen ⟨i.val + 1, by omega⟩ +
            cd.ε * cross 0 (cd.miterVec i) (cd.miterVec ⟨i.val + 1, by omega⟩)) := by ring
      rw [hring]; exact mul_pos cd.hε_pos hinner

/-- Wedge separation at `u` (cell `0`) and at `v` (cell `k'`). -/
private lemma wedge_u_disj {m k' : ℕ} (hk' : 1 ≤ k') {G : SimpleGraph (Fin m)} {p : Fin m → E2}
    {u v b : Fin m} {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q')
    (hp_inj : Function.Injective p) (hq'0 : q' 0 = p u) (hub : G.Adj u b)
    {z : E2} (hz : z ∈ openSeg (p u) (p b)) :
    z ∉ triClosed (p u) (q' ⟨1, by omega⟩) (Lpt cd ⟨0, hk'⟩) ∧
    z ∉ triClosed (q' ⟨1, by omega⟩) (p u) (Rpt cd ⟨0, hk'⟩) := by
  have hbn : 0 < ‖p b - p u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hub.ne.symm (hp_inj h)))
  rcases hz with ⟨t, ht0, ht1, rfl⟩
  let r : ℝ := t * ‖p b - p u‖
  have hr_pos : 0 < r := mul_pos ht0 hbn
  let db : E2 := ‖p b - p u‖⁻¹ • (p b - p u)
  have hdiff_G : (1 - t) • p u + t • p b - p u = r • db := by
    dsimp only [r, db]
    have h1 : (1 - t) • p u + t • p b - p u = t • (p b - p u) := by module
    rw [h1, smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hbn), mul_one]
  have check_sign : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      (1 - t) • p u + t • p b ∉ triClosed (p u) (q' ⟨1, by omega⟩)
        (q' ⟨1, by omega⟩ + (s * cd.ε) • cd.miterVec ⟨0, hk'⟩) := by
    intro s hs ⟨α, β, γ, hα, hβ, hγ, hsum, hpt⟩
    have hdiff_tri : (1 - t) • p u + t • p b - p u =
        (β + γ) • (q' ⟨1, by omega⟩ - q' ⟨0, by omega⟩) + (γ * (s * cd.ε)) • cd.miterVec ⟨0, hk'⟩ := by
      have hq'0' : q' ⟨0, by omega⟩ = p u := hq'0
      rw [hpt, hq'0']
      have h1 : α = 1 - β - γ := by linarith
      rw [h1]; module
    have hvec_eq : r • db = (β + γ) • (cd.segLen 0 • cd.uVec 0) +
        (γ * (s * cd.ε)) • cd.miterVec ⟨0, hk'⟩ := by
      have hd0 : q' ⟨1, by omega⟩ - q' ⟨0, by omega⟩ = cd.segLen 0 • cd.uVec 0 := cd.hdVec 0
      rw [← hdiff_G, hdiff_tri, hd0]
    have hdot_eq : r * dot2 (cd.uVec 0) db =
        (β + γ) * cd.segLen 0 + γ * (s * cd.ε) * dot2 (cd.uVec 0) (cd.miterVec ⟨0, hk'⟩) := by
      have h := congrArg (dot2 (cd.uVec 0)) hvec_eq
      simp only [dot2_add_right, dot2_smul_right, cd.huVec_dot 0, mul_one] at h
      exact h
    have hcr_eq : r * cross 0 (cd.uVec 0) db = γ * (s * cd.ε) := by
      have h := congrArg (cross 0 (cd.uVec 0)) hvec_eq
      have hcp : cross 0 (cd.uVec 0) (cd.miterVec ⟨0, hk'⟩) = 1 := cd.hcross_prev ⟨0, hk'⟩
      simp only [cross_zero_add_right, cross_zero_smul_right, cross_zero_self, mul_zero,
        zero_add, hcp, mul_one] at h
      exact h
    have hbg_pos : 0 < β + γ := by
      by_contra hle
      have hbg0 : β + γ = 0 := le_antisymm (not_lt.mp hle) (by linarith)
      have hβ0 : β = 0 := by linarith
      have hγ0 : γ = 0 := by linarith
      rw [hbg0, hγ0, zero_mul, zero_smul, zero_smul, add_zero] at hvec_eq
      have hdb0 : db = 0 := (smul_eq_zero.mp hvec_eq).resolve_left (ne_of_gt hr_pos)
      have hpb0 : p b - p u = 0 := (smul_eq_zero.mp hdb0).resolve_left (ne_of_gt (inv_pos.mpr hbn))
      exact hub.ne.symm (hp_inj (sub_eq_zero.mp hpb0))
    have hbd := cd.hε_dot_miter ⟨0, hk'⟩ 0 0
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hdot_lb : (β + γ) * (cd.segLen 0 / 2) < r * dot2 (cd.uVec 0) db := by
      have h1 : |γ * (s * cd.ε) * dot2 (cd.uVec 0) (cd.miterVec ⟨0, hk'⟩)| ≤
          γ * (cd.segLen 0 / 4) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hγ, hs_abs, abs_of_pos cd.hε_pos, one_mul]
        nlinarith [hbd, hγ]
      have h2 : -(γ * (cd.segLen 0 / 4)) ≤ γ * (s * cd.ε) * dot2 (cd.uVec 0) (cd.miterVec ⟨0, hk'⟩) :=
        le_trans (neg_le_neg h1) (neg_abs_le _)
      nlinarith [cd.hsegLen_pos 0]
    have hdot_pos : 0 < dot2 (cd.uVec 0) db := by
      have hprod : 0 < r * dot2 (cd.uVec 0) db := lt_trans (mul_pos hbg_pos (half_pos (cd.hsegLen_pos 0))) hdot_lb
      exact pos_of_mul_pos_right hprod (le_of_lt hr_pos)
    have hcr_ub : r * |cross 0 (cd.uVec 0) db| ≤ (β + γ) * cd.ε := by
      have h1 : r * |cross 0 (cd.uVec 0) db| = |r * cross 0 (cd.uVec 0) db| := by
        rw [abs_mul, abs_of_pos hr_pos]
      rw [h1, hcr_eq, abs_mul, abs_mul, abs_of_nonneg hγ, hs_abs, abs_of_pos cd.hε_pos, one_mul]
      nlinarith [cd.hε_pos]
    have hwedge := cd.hwedge_u b hub hdot_pos
    nlinarith [cd.hε_pos, cd.hsegLen_pos 0]
  refine ⟨?_, ?_⟩
  · have h := check_sign 1 (Or.inl rfl)
    simpa [Lpt] using h
  · intro hmem
    apply check_sign (-1) (Or.inr rfl)
    rcases hmem with ⟨α, β, γ, hα, hβ, hγ, hsum, hpt⟩
    refine ⟨β, α, γ, hβ, hα, hγ, by linarith, ?_⟩
    rw [hpt]; dsimp only [Rpt]; module

private lemma wedge_v_disj {m k' : ℕ} (hk' : 1 ≤ k') {G : SimpleGraph (Fin m)} {p : Fin m → E2}
    {u v b : Fin m} {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q')
    (hp_inj : Function.Injective p) (hq'1 : q' (Fin.last (k' + 1)) = p v) (hvb : G.Adj v b)
    {z : E2} (hz : z ∈ openSeg (p v) (p b)) :
    z ∉ triClosed (q' ⟨k', by omega⟩) (p v) (Lpt cd ⟨k' - 1, by omega⟩) ∧
    z ∉ triClosed (q' ⟨k', by omega⟩) (Rpt cd ⟨k' - 1, by omega⟩) (p v) := by
  have hbn : 0 < ‖p b - p v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hvb.ne.symm (hp_inj h)))
  rcases hz with ⟨t, ht0, ht1, rfl⟩
  let r : ℝ := t * ‖p b - p v‖
  have hr_pos : 0 < r := mul_pos ht0 hbn
  let db : E2 := ‖p b - p v‖⁻¹ • (p b - p v)
  let uk : E2 := -cd.uVec ⟨k', by omega⟩
  have huk_dot : dot2 uk uk = 1 := by
    dsimp only [uk]; unfold dot2; simp only [PiLp.neg_apply, mul_neg, neg_mul, neg_neg]
    exact cd.huVec_dot ⟨k', by omega⟩
  have hdiff_G : (1 - t) • p v + t • p b - p v = r • db := by
    dsimp only [r, db]
    have h1 : (1 - t) • p v + t • p b - p v = t • (p b - p v) := by module
    rw [h1, smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hbn), mul_one]
  have hq_idx : (⟨k' - 1 + 1, by omega⟩ : Fin (k' + 2)) = ⟨k', by omega⟩ := Fin.ext (by dsimp; omega)
  have hq_last : q' ⟨k' + 1, by omega⟩ = p v := hq'1
  have check_sign : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      (1 - t) • p v + t • p b ∉ triClosed (p v) (q' ⟨k', by omega⟩)
        (q' ⟨k', by omega⟩ + (s * cd.ε) • cd.miterVec ⟨k' - 1, by omega⟩) := by
    intro s hs ⟨α, β, γ, hα, hβ, hγ, hsum, hpt⟩
    have hdiff_tri : (1 - t) • p v + t • p b - p v =
        (β + γ) • (-(q' ⟨k' + 1, by omega⟩ - q' ⟨k', by omega⟩)) +
        (γ * (s * cd.ε)) • cd.miterVec ⟨k' - 1, by omega⟩ := by
      rw [hpt, hq_last]
      have h1 : α = 1 - β - γ := by linarith
      rw [h1]; module
    have hvec_eq : r • db = (β + γ) • (cd.segLen ⟨k', by omega⟩ • uk) +
        (γ * (s * cd.ε)) • cd.miterVec ⟨k' - 1, by omega⟩ := by
      rw [← hdiff_G, hdiff_tri, cd.hdVec ⟨k', by omega⟩]; dsimp only [uk]; module
    have hdot_eq : r * dot2 uk db =
        (β + γ) * cd.segLen ⟨k', by omega⟩ + γ * (s * cd.ε) * dot2 uk (cd.miterVec ⟨k' - 1, by omega⟩) := by
      have h := congrArg (dot2 uk) hvec_eq
      simp only [dot2_add_right, dot2_smul_right, huk_dot, mul_one] at h
      exact h
    have hcr_m : cross 0 uk (cd.miterVec ⟨k' - 1, by omega⟩) = -1 := by
      dsimp only [uk]; rw [cross_zero_neg_left]
      have hfin : (⟨k', by omega⟩ : Fin (k' + 1)) = ⟨(k' - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin, cd.hcross_next ⟨k' - 1, by omega⟩]
    have hcr_eq : r * cross 0 uk db = -(γ * (s * cd.ε)) := by
      have h := congrArg (cross 0 uk) hvec_eq
      simp only [cross_zero_add_right, cross_zero_smul_right, cross_zero_self, mul_zero,
        zero_add, hcr_m, mul_neg, mul_one] at h
      exact h
    have hbg_pos : 0 < β + γ := by
      by_contra hle
      have hbg0 : β + γ = 0 := le_antisymm (not_lt.mp hle) (by linarith)
      have hβ0 : β = 0 := by linarith
      have hγ0 : γ = 0 := by linarith
      rw [hbg0, hγ0, zero_mul, zero_smul, zero_smul, add_zero] at hvec_eq
      have hdb0 : db = 0 := (smul_eq_zero.mp hvec_eq).resolve_left (ne_of_gt hr_pos)
      have hpb0 : p b - p v = 0 := (smul_eq_zero.mp hdb0).resolve_left (ne_of_gt (inv_pos.mpr hbn))
      exact hvb.ne.symm (hp_inj (sub_eq_zero.mp hpb0))
    have hbd : cd.ε * |dot2 uk (cd.miterVec ⟨k' - 1, by omega⟩)| < cd.segLen ⟨k', by omega⟩ / 4 := by
      dsimp only [uk]; rw [dot2_neg_left, abs_neg]
      exact cd.hε_dot_miter ⟨k' - 1, by omega⟩ ⟨k', by omega⟩ ⟨k', by omega⟩
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hdot_lb : (β + γ) * (cd.segLen ⟨k', by omega⟩ / 2) < r * dot2 uk db := by
      have h1 : |γ * (s * cd.ε) * dot2 uk (cd.miterVec ⟨k' - 1, by omega⟩)| ≤
          γ * (cd.segLen ⟨k', by omega⟩ / 4) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hγ, hs_abs, abs_of_pos cd.hε_pos, one_mul]
        nlinarith [hbd, hγ]
      have h2 : -(γ * (cd.segLen ⟨k', by omega⟩ / 4)) ≤
          γ * (s * cd.ε) * dot2 uk (cd.miterVec ⟨k' - 1, by omega⟩) :=
        le_trans (neg_le_neg h1) (neg_abs_le _)
      nlinarith [cd.hsegLen_pos ⟨k', by omega⟩]
    have hdot_pos : 0 < dot2 uk db := by
      have hprod : 0 < r * dot2 uk db := lt_trans (mul_pos hbg_pos (half_pos (cd.hsegLen_pos _))) hdot_lb
      exact pos_of_mul_pos_right hprod (le_of_lt hr_pos)
    have hcr_ub : r * |cross 0 uk db| ≤ (β + γ) * cd.ε := by
      have h1 : r * |cross 0 uk db| = |r * cross 0 uk db| := by rw [abs_mul, abs_of_pos hr_pos]
      rw [h1, hcr_eq, abs_neg, abs_mul, abs_mul, abs_of_nonneg hγ, hs_abs, abs_of_pos cd.hε_pos, one_mul]
      nlinarith [cd.hε_pos]
    have hwedge := cd.hwedge_v b hvb hdot_pos
    nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨k', by omega⟩]
  refine ⟨?_, ?_⟩
  · intro hmem; apply check_sign 1 (Or.inl rfl)
    rcases hmem with ⟨α, β, γ, hα, hβ, hγ, hsum, hpt⟩
    refine ⟨β, α, γ, hβ, hα, hγ, by linarith, ?_⟩
    rw [hpt]; dsimp only [Lpt]; rw [hq_idx]; module
  · intro hmem; apply check_sign (-1) (Or.inr rfl)
    rcases hmem with ⟨α, β, γ, hα, hβ, hγ, hsum, hpt⟩
    refine ⟨γ, α, β, hγ, hα, hβ, by linarith, ?_⟩
    rw [hpt]; dsimp only [Rpt]; rw [hq_idx]; module

/-- Classify any vertex `w : Fin (m + 2 * k' + 0 + k')` into `G`-vertex or bend vertex `(i, tag)`. -/
private lemma classify_base_vert {m k' : ℕ} (u v : Fin m) (w : Fin (m + 2 * k' + 0 + k')) :
    (∃ a : Fin m, w = ⟨a.val, by omega⟩) ∨
    (∃ i : Fin k', w = cL u v ⟨i.val + 1, by omega⟩ ∨ w = cR u v ⟨i.val + 1, by omega⟩ ∨
      w = cQ u v ⟨i.val + 1, by omega⟩) := by
  by_cases h1 : w.val < m
  · exact Or.inl ⟨⟨w.val, h1⟩, Fin.ext rfl⟩
  · right
    by_cases h2 : w.val < m + k'
    · refine ⟨⟨w.val - m, by omega⟩, Or.inl ?_⟩
      dsimp only [cL, topBdry]; rw [dif_neg (by omega), dif_neg (by omega)]; ext; dsimp; omega
    · by_cases h3 : w.val < m + 2 * k'
      · refine ⟨⟨w.val - (m + k'), by omega⟩, Or.inr (Or.inl ?_)⟩
        dsimp only [cR, botBdry]; rw [dif_neg (by omega), dif_neg (by omega)]; ext; dsimp; omega
      · refine ⟨⟨w.val - (m + 2 * k'), by omega⟩, Or.inr (Or.inr ?_)⟩
        dsimp only [cQ, polyVert]; rw [dif_neg (by omega), dif_neg (by omega)]; ext; dsimp; omega

private lemma bend_vert_dist_S {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q')
    (hq'0 : q' 0 = p u) (hq'1 : q' (Fin.last (k' + 1)) = p v) (i : Fin k')
    {w : Fin (m + 2 * k' + 0 + k')}
    (hw : w = cL u v ⟨i.val + 1, by omega⟩ ∨ w = cR u v ⟨i.val + 1, by omega⟩ ∨
      w = cQ u v ⟨i.val + 1, by omega⟩) :
    ‖pBase cd w - q' ⟨i.val + 1, by omega⟩‖ ≤ cd.M * cd.ε := by
  have hMe : 0 ≤ cd.M * cd.ε := mul_nonneg (by linarith [cd.hM_ge1]) (le_of_lt cd.hε_pos)
  rcases hw with rfl | rfl | rfl
  · rw [pBase_L_mid cd i]; exact norm_Lpt_sub_q cd i
  · rw [pBase_R_mid cd i]; exact norm_Rpt_sub_q cd i
  · rw [pBase_Q cd hq'0 hq'1, sub_self, norm_zero]; exact hMe

private lemma pBase_injective {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q')
    (hp_inj : Function.Injective p) (hq'0 : q' 0 = p u) (hq'1 : q' (Fin.last (k' + 1)) = p v) :
    Function.Injective (pBase cd) := by
  intro w₁ w₂ heq
  have hG_ne_bend : ∀ (a : Fin m) (i : Fin k') (w : Fin (m + 2 * k' + 0 + k')),
      (w = cL u v ⟨i.val + 1, by omega⟩ ∨ w = cR u v ⟨i.val + 1, by omega⟩ ∨
        w = cQ u v ⟨i.val + 1, by omega⟩) →
      pBase cd ⟨a.val, by omega⟩ ≠ pBase cd w := by
    intro a i w hw hsame
    rw [pBase_G] at hsame
    have hdist := bend_vert_dist_S cd hq'0 hq'1 i hw
    rw [← hsame] at hdist
    by_cases h1 : ¬ (a = u ∧ i.val = 0) ∧ ¬ (a = v ∧ i.val = k')
    · have hgt := cd.hdist_vert a ⟨i.val, by omega⟩ h1.1 h1.2 (q' ⟨i.val + 1, by omega⟩) (right_mem_closedSeg _ _)
      linarith
    · by_cases hau : a = u ∧ i.val = 0
      · obtain ⟨hau_eq, hi0⟩ := hau
        have hq0_eq : q' ⟨i.val, by omega⟩ = p a := by
          have : (⟨i.val, by omega⟩ : Fin (k' + 2)) = 0 := Fin.ext hi0
          rw [this, hq'0, hau_eq]
        rcases hw with rfl | rfl | rfl
        · rw [pBase_L_mid cd i] at hsame
          have h1' := lineFn_q0 q' ⟨i.val, by omega⟩
          have h2' := lineFn_L1 cd i
          rw [hq0_eq, hsame, h2'] at h1'
          nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨i.val, by omega⟩]
        · rw [pBase_R_mid cd i] at hsame
          have h1' := lineFn_q0 q' ⟨i.val, by omega⟩
          have h2' := lineFn_R1 cd i
          rw [hq0_eq, hsame, h2'] at h1'
          nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨i.val, by omega⟩]
        · rw [pBase_Q cd hq'0 hq'1] at hsame
          have hlen := cd.hsegLen_pos ⟨i.val, by omega⟩
          have hsub : q' ⟨i.val + 1, by omega⟩ - q' ⟨i.val, by omega⟩ = 0 := by rw [hq0_eq, hsame, sub_self]
          have hnorm := cd.hdVec ⟨i.val, by omega⟩
          rw [hsub] at hnorm
          have h0 : ‖cd.segLen ⟨i.val, by omega⟩ • cd.uVec ⟨i.val, by omega⟩‖ = 0 := by rw [← hnorm, norm_zero]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlen, cd.huVec_norm, mul_one] at h0
          linarith
      · have hnotv : ¬ (a = v ∧ i.val = k') := fun h => by omega
        exact h1 ⟨hau, hnotv⟩
  rcases classify_base_vert u v w₁ with ⟨a₁, rfl⟩ | ⟨i₁, hw₁⟩ <;>
    rcases classify_base_vert u v w₂ with ⟨a₂, rfl⟩ | ⟨i₂, hw₂⟩
  · rw [pBase_G, pBase_G] at heq; exact Fin.ext (by dsimp; exact congrArg Fin.val (hp_inj heq))
  · exact absurd heq (hG_ne_bend a₁ i₂ w₂ hw₂)
  · exact absurd heq.symm (hG_ne_bend a₂ i₁ w₁ hw₁)
  · by_cases hi : i₁ = i₂
    · subst hi
      have hne_LR : ∀ i : Fin k', Lpt cd i ≠ Rpt cd i ∧ Lpt cd i ≠ q' ⟨i.val + 1, by omega⟩ ∧
          Rpt cd i ≠ q' ⟨i.val + 1, by omega⟩ := fun i => by
        have hL := lineFn_L1 cd i; have hR := lineFn_R1 cd i; have hQ := lineFn_q1 q' ⟨i.val, by omega⟩
        have hpos := mul_pos cd.hε_pos (cd.hsegLen_pos ⟨i.val, by omega⟩)
        refine ⟨fun h => by rw [h] at hL; linarith, fun h => by rw [h] at hL; linarith,
          fun h => by rw [h] at hR; linarith⟩
      rcases hw₁ with rfl | rfl | rfl <;> rcases hw₂ with rfl | rfl | rfl
      · rfl
      · rw [pBase_L_mid, pBase_R_mid] at heq; exact absurd heq (hne_LR i₁).1
      · rw [pBase_L_mid, pBase_Q cd hq'0 hq'1] at heq; exact absurd heq (hne_LR i₁).2.1
      · rw [pBase_R_mid, pBase_L_mid] at heq; exact absurd heq.symm (hne_LR i₁).1
      · rfl
      · rw [pBase_R_mid, pBase_Q cd hq'0 hq'1] at heq; exact absurd heq (hne_LR i₁).2.2
      · rw [pBase_Q cd hq'0 hq'1, pBase_L_mid] at heq; exact absurd heq.symm (hne_LR i₁).2.1
      · rw [pBase_Q cd hq'0 hq'1, pBase_R_mid] at heq; exact absurd heq.symm (hne_LR i₁).2.2
      · rfl
    · exfalso
      have hord : i₁.val < i₂.val ∨ i₂.val < i₁.val := Nat.lt_or_gt_of_ne (fun h => hi (Fin.ext h))
      have check_lt : ∀ (a b : Fin k') (wa wb : Fin (m + 2 * k' + 0 + k')),
          a.val < b.val →
          (wa = cL u v ⟨a.val + 1, by omega⟩ ∨ wa = cR u v ⟨a.val + 1, by omega⟩ ∨ wa = cQ u v ⟨a.val + 1, by omega⟩) →
          (wb = cL u v ⟨b.val + 1, by omega⟩ ∨ wb = cR u v ⟨b.val + 1, by omega⟩ ∨ wb = cQ u v ⟨b.val + 1, by omega⟩) →
          pBase cd wa = pBase cd wb → False := by
        intro a b wa wb hab hwa hwb hsame
        by_cases hadj : b.val = a.val + 1
        · have h0 : miterFn cd a (pBase cd wa) = 0 := by
            rcases hwa with rfl | rfl | rfl
            · rw [pBase_L_mid]; exact (miterFn_zero_at_bend cd a).2.1
            · rw [pBase_R_mid]; exact (miterFn_zero_at_bend cd a).2.2
            · rw [pBase_Q cd hq'0 hq'1]; exact (miterFn_zero_at_bend cd a).1
          have hneg : miterFn cd a (pBase cd wb) < 0 := by
            have hfin : (⟨b.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨a.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
            rcases hwb with rfl | rfl | rfl
            · rw [hfin]; exact (miterFn_neg_right cd hq'1 a).2.1
            · rw [hfin]; exact (miterFn_neg_right cd hq'1 a).2.2
            · rw [hfin]; exact (miterFn_neg_right cd hq'1 a).1
          rw [hsame] at h0; linarith
        · have hgap : a.val + 2 ≤ b.val := by omega
          have h1 := bend_vert_dist_S cd hq'0 hq'1 a hwa
          have h2 := bend_vert_dist_S cd hq'0 hq'1 b hwb
          have hgt := cd.hdist_nonadj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hgap
            (q' ⟨a.val + 1, by omega⟩) (right_mem_closedSeg _ _)
            (q' ⟨b.val + 1, by omega⟩) (right_mem_closedSeg _ _)
          have htri : ‖q' ⟨a.val + 1, by omega⟩ - q' ⟨b.val + 1, by omega⟩‖ ≤
              ‖pBase cd wa - q' ⟨a.val + 1, by omega⟩‖ + ‖pBase cd wb - q' ⟨b.val + 1, by omega⟩‖ := by
            have heq' : q' ⟨a.val + 1, by omega⟩ - q' ⟨b.val + 1, by omega⟩ =
                -(pBase cd wa - q' ⟨a.val + 1, by omega⟩) + (pBase cd wb - q' ⟨b.val + 1, by omega⟩) := by
              rw [hsame]; abel
            rw [heq']; exact le_trans (norm_add_le _ _) (by rw [norm_neg])
          linarith
      rcases hord with hlt | hgt
      · exact check_lt i₁ i₂ w₁ w₂ hlt hw₁ hw₂ heq
      · exact check_lt i₂ i₁ w₂ w₁ hgt hw₂ hw₁ heq.symm

set_option maxHeartbeats 800000 in
/-- Every triangle in cell `j` is disjoint from every non-member vertex `w` of `pBase`. -/
private lemma corridor_tris_empty {m k' : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → E2} {u v : Fin m}
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q')
    (hq'0 : q' 0 = p u) (hq'1 : q' (Fin.last (k' + 1)) = p v) (i : Fin k') :
    let Qi := cQ (k' := k') u v ⟨i.val, by omega⟩
    let Qi1 := cQ (k' := k') u v ⟨i.val + 1, by omega⟩
    let Li1 := cL (k' := k') u v ⟨i.val + 1, by omega⟩
    let Li2 := cL (k' := k') u v ⟨i.val + 2, by omega⟩
    let Ri1 := cR (k' := k') u v ⟨i.val + 1, by omega⟩
    let Ri2 := cR (k' := k') u v ⟨i.val + 2, by omega⟩
    IsEmptyTri (pBase cd) (EBase G u v) Qi Qi1 Li1 ∧
    IsEmptyTri (pBase cd) (EBase G u v) Qi1 Li2 Li1 ∧
    IsEmptyTri (pBase cd) (EBase G u v) Qi1 Qi Ri1 ∧
    IsEmptyTri (pBase cd) (EBase G u v) Qi1 Ri1 Ri2 := by
  dsimp only
  have hmem_E : ∀ (a b c : Fin (m + 2 * k' + 0 + k')),
      triEdges a b c ⊆ E_corr_base (k' := k') u v →
      ({a, b} : Finset _) ∈ EBase G u v ∧ ({b, c} : Finset _) ∈ EBase G u v ∧
      ({c, a} : Finset _) ∈ EBase G u v := fun a b c hsub =>
    ⟨Finset.mem_union_right _ (hsub (by simp [triEdges])),
     Finset.mem_union_right _ (hsub (by simp [triEdges])),
     Finset.mem_union_right _ (hsub (by simp [triEdges]))⟩
  have hsub_i : ∀ (a b c : Fin (m + 2 * k' + 0 + k')),
      triEdges a b c ⊆
        (triEdges (cQ u v ⟨i.val, by omega⟩) (cQ u v ⟨i.val + 1, by omega⟩) (cL u v ⟨i.val + 1, by omega⟩) ∪
         triEdges (cQ u v ⟨i.val + 1, by omega⟩) (cL u v ⟨i.val + 2, by omega⟩) (cL u v ⟨i.val + 1, by omega⟩) ∪
         triEdges (cQ u v ⟨i.val + 1, by omega⟩) (cQ u v ⟨i.val, by omega⟩) (cR u v ⟨i.val + 1, by omega⟩) ∪
         triEdges (cQ u v ⟨i.val + 1, by omega⟩) (cR u v ⟨i.val + 1, by omega⟩) (cR u v ⟨i.val + 2, by omega⟩)) →
      triEdges a b c ⊆ E_corr_base (k' := k') u v := fun a b c h e he =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h he⟩
  obtain ⟨hpos1, hpos2, hpos3, hpos4⟩ := corridor_tris_pos cd hq'0 hq'1 i
  -- Common distance filter for any triangle in cell `j`
  have hfilter_out : ∀ (j : Fin (k' + 1)) (a b c : Fin (m + 2 * k' + 0 + k')),
      (∃ z' ∈ closedSeg (q' ⟨j.val, by omega⟩) (q' ⟨j.val + 1, by omega⟩), ‖pBase cd a - z'‖ ≤ cd.M * cd.ε) →
      (∃ z' ∈ closedSeg (q' ⟨j.val, by omega⟩) (q' ⟨j.val + 1, by omega⟩), ‖pBase cd b - z'‖ ≤ cd.M * cd.ε) →
      (∃ z' ∈ closedSeg (q' ⟨j.val, by omega⟩) (q' ⟨j.val + 1, by omega⟩), ‖pBase cd c - z'‖ ≤ cd.M * cd.ε) →
      (j.val = 0 → (⟨u.val, by omega⟩ : Fin _) ∈ ({a, b, c} : Finset _)) →
      (j.val = k' → (⟨v.val, by omega⟩ : Fin _) ∈ ({a, b, c} : Finset _)) →
      ∀ w : Fin (m + 2 * k' + 0 + k'), w ∉ ({a, b, c} : Finset _) →
        pBase cd w ∈ triClosed (pBase cd a) (pBase cd b) (pBase cd c) →
        ∃ i' : Fin k', (i'.val = j.val ∨ i'.val + 1 = j.val) ∧
          (w = cL u v ⟨i'.val + 1, by omega⟩ ∨ w = cR u v ⟨i'.val + 1, by omega⟩ ∨
            w = cQ u v ⟨i'.val + 1, by omega⟩) := by
    intro j a b c ha hb hc hu0 hv0 w hwnot hw_in
    obtain ⟨z', hz'S, hdist_z⟩ := triClosed_dist_to_closedSeg hw_in ha hb hc
    rcases classify_base_vert u v w with ⟨g, rfl⟩ | ⟨i', hwi'⟩
    · exfalso
      have hnu : ¬ (g = u ∧ j.val = 0) := by rintro ⟨rfl, hj0⟩; exact hwnot (hu0 hj0)
      have hnv : ¬ (g = v ∧ j.val = k') := by rintro ⟨rfl, hjk⟩; exact hwnot (hv0 hjk)
      rw [pBase_G] at hdist_z
      linarith [cd.hdist_vert g j hnu hnv z' hz'S]
    · by_cases hnear : i'.val = j.val ∨ i'.val + 1 = j.val
      · exact ⟨i', hnear, hwi'⟩
      · exfalso
        have hdw := bend_vert_dist_S cd hq'0 hq'1 i' hwi'
        by_cases hlt : i'.val + 2 ≤ j.val
        · have hgt := cd.hdist_nonadj ⟨i'.val, by omega⟩ j hlt
            (q' ⟨i'.val + 1, by omega⟩) (right_mem_closedSeg _ _) z' hz'S
          have htri : ‖q' ⟨i'.val + 1, by omega⟩ - z'‖ ≤
              ‖pBase cd w - q' ⟨i'.val + 1, by omega⟩‖ + ‖pBase cd w - z'‖ := by
            have heq' : q' ⟨i'.val + 1, by omega⟩ - z' =
                -(pBase cd w - q' ⟨i'.val + 1, by omega⟩) + (pBase cd w - z') := by abel
            rw [heq']; exact le_trans (norm_add_le _ _) (by rw [norm_neg])
          linarith
        · have hgt_idx : j.val + 2 ≤ i'.val + 1 := by omega
          have hgt := cd.hdist_nonadj j ⟨i'.val + 1, by omega⟩ hgt_idx
            z' hz'S (q' ⟨i'.val + 1, by omega⟩) (left_mem_closedSeg _ _)
          have htri : ‖z' - q' ⟨i'.val + 1, by omega⟩‖ ≤
              ‖pBase cd w - z'‖ + ‖pBase cd w - q' ⟨i'.val + 1, by omega⟩‖ := by
            have heq' : z' - q' ⟨i'.val + 1, by omega⟩ =
                -(pBase cd w - z') + (pBase cd w - q' ⟨i'.val + 1, by omega⟩) := by abel
            rw [heq']; exact le_trans (norm_add_le _ _) (by rw [norm_neg])
          linarith
  have hd_i := cell_vert_dist_S cd hq'0 hq'1 ⟨i.val, by omega⟩
  have hd_i1 := cell_vert_dist_S cd hq'0 hq'1 ⟨i.val + 1, by omega⟩
  -- T1: (Qi, Qi1, Li1) in cell i
  have hT1 : IsEmptyTri (pBase cd) (EBase G u v)
      (cQ u v ⟨i.val, by omega⟩) (cQ u v ⟨i.val + 1, by omega⟩) (cL u v ⟨i.val + 1, by omega⟩) := by
    obtain ⟨he1, he2, he3⟩ := hmem_E (cQ u v ⟨i.val, by omega⟩) (cQ u v ⟨i.val + 1, by omega⟩)
      (cL u v ⟨i.val + 1, by omega⟩) (hsub_i _ _ _ (by intro e he; simp only [Finset.mem_union]; tauto))
    refine ⟨he1, he2, he3, hpos1, fun w hwnot hwin => ?_⟩
    obtain ⟨i', hnear, hwi'⟩ := hfilter_out ⟨i.val, by omega⟩ _ _ _ hd_i.1 hd_i.2.1 hd_i.2.2.2.1
      (fun hi0 => by
        dsimp at hi0
        have hq : cQ (k' := k') u v ⟨i.val, by omega⟩ = ⟨u.val, by omega⟩ := by
          dsimp [cQ, polyVert]; rw [dif_pos hi0]
        rw [← hq]; simp)
      (fun hik => by dsimp at hik; omega) w hwnot hwin
    rcases hnear with hsame | hprev
    · have hi'eq : i' = i := Fin.ext (by dsimp at hsame; omega); subst i'
      rcases hwi' with rfl | rfl | rfl
      · exact hwnot (by simp)
      · -- w = R_{i+1}: lineFn i < 0 on w, ≥ 0 on T1
        apply not_mem_triClosed_of_affCross_neg (base := q' ⟨i.val, by omega⟩)
          (dir := q' ⟨i.val + 1, by omega⟩ - q' ⟨i.val, by omega⟩)
          (by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q0 q' ⟨i.val, by omega⟩).symm)
          (by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q1 q' ⟨i.val, by omega⟩).symm)
          (by rw [pBase_L_mid cd i]; exact le_of_lt (by rw [show affCross _ _ _ = lineFn q' ⟨i.val, by omega⟩ (Lpt cd i) from rfl, lineFn_L1]; exact mul_pos cd.hε_pos (cd.hsegLen_pos _)))
          (by rw [pBase_R_mid cd i]; change lineFn q' ⟨i.val, by omega⟩ (Rpt cd i) < 0; rw [lineFn_R1]; nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨i.val, by omega⟩])
          hwin
      · exact hwnot (by simp)
    · -- i' + 1 = i: w ∈ {L_i, R_i, Q_i}
      dsimp at hprev
      have hfin : (⟨i'.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨i.val, by omega⟩ := Fin.ext hprev
      rcases hwi' with rfl | rfl | rfl
      · -- w = L_i: diagTopFn (Qi → Li1) is > 0 on L_i, ≤ 0 on T1
        have hpos_diag : 0 < cross (pBase cd (cQ u v ⟨i.val, by omega⟩))
            (pBase cd (cL u v ⟨i.val + 1, by omega⟩)) (pBase cd (cL u v ⟨i'.val + 1, by omega⟩)) := by
          have hfin1 : (⟨i.val, by omega⟩ : Fin (k' + 2)) = ⟨i'.val + 1, by omega⟩ := Fin.ext hprev.symm
          have hfin2 : (⟨i.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨i'.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin1, hfin2]; exact (corridor_tris_pos cd hq'0 hq'1 i').2.1
        apply not_mem_triClosed_of_affCross_pos (base := pBase cd (cQ u v ⟨i.val, by omega⟩))
          (dir := pBase cd (cL u v ⟨i.val + 1, by omega⟩) - pBase cd (cQ u v ⟨i.val, by omega⟩))
          (by unfold affCross; simp [cross_zero_right])
          (by unfold affCross; rw [← cross_eq_zero_sub, cross_swap23]; linarith)
          (by unfold affCross; exact le_of_eq (cross_zero_self _))
          (by unfold affCross; rw [← cross_eq_zero_sub]; exact hpos_diag)
          hwin
      · -- w = R_i: lineFn i < 0 on w, ≥ 0 on T1
        apply not_mem_triClosed_of_affCross_neg (base := q' ⟨i.val, by omega⟩)
          (dir := q' ⟨i.val + 1, by omega⟩ - q' ⟨i.val, by omega⟩)
          (by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q0 q' ⟨i.val, by omega⟩).symm)
          (by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q1 q' ⟨i.val, by omega⟩).symm)
          (by rw [pBase_L_mid cd i]; exact le_of_lt (by rw [show affCross _ _ _ = lineFn q' ⟨i.val, by omega⟩ (Lpt cd i) from rfl, lineFn_L1]; exact mul_pos cd.hε_pos (cd.hsegLen_pos _)))
          (by rw [pBase_R_mid cd i']; change lineFn q' ⟨i.val, by omega⟩ (Rpt cd i') < 0
              have hidx : (⟨i.val, by omega⟩ : Fin (k' + 1)) = ⟨i'.val + 1, by omega⟩ := Fin.ext hprev.symm
              rw [hidx, lineFn_R0]; nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨i'.val + 1, by omega⟩])
          hwin
      · rw [hfin] at hwnot; exact hwnot (by simp)
  -- T2: (Qi1, Li2, Li1) in cell i + 1
  have hT2 : IsEmptyTri (pBase cd) (EBase G u v)
      (cQ u v ⟨i.val + 1, by omega⟩) (cL u v ⟨i.val + 2, by omega⟩) (cL u v ⟨i.val + 1, by omega⟩) := by
    obtain ⟨he1, he2, he3⟩ := hmem_E (cQ u v ⟨i.val + 1, by omega⟩) (cL u v ⟨i.val + 2, by omega⟩)
      (cL u v ⟨i.val + 1, by omega⟩) (hsub_i _ _ _ (by intro e he; simp only [Finset.mem_union]; tauto))
    refine ⟨he1, he2, he3, hpos2, fun w hwnot hwin => ?_⟩
    obtain ⟨i', hnear, hwi'⟩ := hfilter_out ⟨i.val + 1, by omega⟩ _ _ _ hd_i1.1 hd_i1.2.2.2.1 hd_i1.2.2.1
      (fun hi0 => by dsimp at hi0; omega) (fun hik => by
        dsimp at hik
        have hfin : (⟨i.val + 2, by omega⟩ : Fin (k' + 2)) = ⟨k' + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hv_eq : cL (k' := k') u v ⟨i.val + 2, by omega⟩ = ⟨v.val, by omega⟩ := by
          rw [hfin]; apply Fin.ext; dsimp [cL, topBdry]; split_ifs <;> (try dsimp) <;> omega
        rw [← hv_eq]; simp) w hwnot hwin
    have hL2_nonneg : 0 ≤ lineFn q' ⟨i.val + 1, by omega⟩ (pBase cd (cL u v ⟨i.val + 2, by omega⟩)) := by
      by_cases hik : i.val + 2 = k' + 1
      · have hfin : (⟨i.val + 2, by omega⟩ : Fin (k' + 2)) = ⟨k' + 1, by omega⟩ := Fin.ext hik
        rw [hfin, pBase_L_last cd hq'1]
        have hfin2 : (⟨k' + 1, by omega⟩ : Fin (k' + 2)) = ⟨i.val + 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin2]; exact le_of_eq (lineFn_q1 q' ⟨i.val + 1, by omega⟩).symm
      · rw [pBase_L_mid cd ⟨i.val + 1, by omega⟩]
        have hline := lineFn_L1 cd ⟨i.val + 1, by omega⟩
        rw [hline]
        exact le_of_lt (mul_pos cd.hε_pos (cd.hsegLen_pos _))
    rcases hnear with hnext | hsame
    · -- i' = i + 1 (so i + 1 < k')
      dsimp at hnext
      have hi1_lt : i.val + 1 < k' := by omega
      have hfin : (⟨i'.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨i.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rcases hwi' with rfl | rfl | rfl
      · rw [hfin] at hwnot; exact hwnot (by simp)
      · -- w = R_{i+2}: lineFn (i+1) < 0 on w, ≥ 0 on T2
        apply not_mem_triClosed_of_affCross_neg (base := q' ⟨i.val + 1, by omega⟩)
          (dir := q' ⟨i.val + 2, by omega⟩ - q' ⟨i.val + 1, by omega⟩)
          (by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q0 q' ⟨i.val + 1, by omega⟩).symm)
          hL2_nonneg
          (by rw [pBase_L_mid cd i]; exact le_of_lt (by change 0 < lineFn q' ⟨i.val + 1, by omega⟩ (Lpt cd i); rw [lineFn_L0]; exact mul_pos cd.hε_pos (cd.hsegLen_pos _)))
          (by rw [pBase_R_mid cd i']; change lineFn q' ⟨i.val + 1, by omega⟩ (Rpt cd i') < 0
              have hidx : (⟨i.val + 1, by omega⟩ : Fin (k' + 1)) = ⟨i'.val, by omega⟩ := Fin.ext hnext.symm
              rw [hidx, lineFn_R1]; nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨i'.val, by omega⟩])
          hwin
      · -- w = Q_{i+2}: diagTopFn (Qi1 → Li2) is < 0 on Q_{i+2}, ≥ 0 on T2
        have hneg_diag : cross (pBase cd (cQ u v ⟨i.val + 1, by omega⟩))
            (pBase cd (cL u v ⟨i.val + 2, by omega⟩)) (pBase cd (cQ u v ⟨i'.val + 1, by omega⟩)) < 0 := by
          rw [cross_swap23]
          have hfin1 : (⟨i.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨i'.val, by omega⟩ := Fin.ext hnext.symm
          have hfin2 : (⟨i.val + 2, by omega⟩ : Fin (k' + 2)) = ⟨i'.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin1, hfin2]; linarith [(corridor_tris_pos cd hq'0 hq'1 i').1]
        apply not_mem_triClosed_of_affCross_neg (base := pBase cd (cQ u v ⟨i.val + 1, by omega⟩))
          (dir := pBase cd (cL u v ⟨i.val + 2, by omega⟩) - pBase cd (cQ u v ⟨i.val + 1, by omega⟩))
          (by unfold affCross; simp [cross_zero_right])
          (by unfold affCross; exact le_of_eq (cross_zero_self _).symm)
          (by unfold affCross; rw [← cross_eq_zero_sub]; exact le_of_lt hpos2)
          (by unfold affCross; rw [← cross_eq_zero_sub]; exact hneg_diag)
          hwin
    · have hi'eq : i' = i := Fin.ext (by dsimp at hsame; omega); subst i'
      rcases hwi' with rfl | rfl | rfl
      · exact hwnot (by simp)
      · -- w = R_{i+1}: lineFn (i+1) < 0 on w, ≥ 0 on T2
        apply not_mem_triClosed_of_affCross_neg (base := q' ⟨i.val + 1, by omega⟩)
          (dir := q' ⟨i.val + 2, by omega⟩ - q' ⟨i.val + 1, by omega⟩)
          (by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q0 q' ⟨i.val + 1, by omega⟩).symm)
          hL2_nonneg
          (by rw [pBase_L_mid cd i]; exact le_of_lt (by change 0 < lineFn q' ⟨i.val + 1, by omega⟩ (Lpt cd i); rw [lineFn_L0]; exact mul_pos cd.hε_pos (cd.hsegLen_pos _)))
          (by rw [pBase_R_mid cd i]; change lineFn q' ⟨i.val + 1, by omega⟩ (Rpt cd i) < 0
              rw [lineFn_R0]; nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨i.val + 1, by omega⟩])
          hwin
      · exact hwnot (by simp)
  -- T3: (Qi1, Qi, Ri1) in cell i
  have hT3 : IsEmptyTri (pBase cd) (EBase G u v)
      (cQ u v ⟨i.val + 1, by omega⟩) (cQ u v ⟨i.val, by omega⟩) (cR u v ⟨i.val + 1, by omega⟩) := by
    obtain ⟨he1, he2, he3⟩ := hmem_E (cQ u v ⟨i.val + 1, by omega⟩) (cQ u v ⟨i.val, by omega⟩)
      (cR u v ⟨i.val + 1, by omega⟩) (hsub_i _ _ _ (by intro e he; simp only [Finset.mem_union]; tauto))
    refine ⟨he1, he2, he3, hpos3, fun w hwnot hwin => ?_⟩
    obtain ⟨i', hnear, hwi'⟩ := hfilter_out ⟨i.val, by omega⟩ _ _ _ hd_i.2.1 hd_i.1 hd_i.2.2.2.2.2
      (fun hi0 => by
        dsimp at hi0
        have hq : cQ (k' := k') u v ⟨i.val, by omega⟩ = ⟨u.val, by omega⟩ := by
          dsimp [cQ, polyVert]; rw [dif_pos hi0]
        rw [← hq]; simp)
      (fun hik => by dsimp at hik; omega) w hwnot hwin
    rcases hnear with hsame | hprev
    · have hi'eq : i' = i := Fin.ext (by dsimp at hsame; omega); subst i'
      rcases hwi' with rfl | rfl | rfl
      · -- w = L_{i+1}: lineFn i > 0 on w, ≤ 0 on T3
        apply not_mem_triClosed_of_affCross_pos (base := q' ⟨i.val, by omega⟩)
          (dir := q' ⟨i.val + 1, by omega⟩ - q' ⟨i.val, by omega⟩)
          (by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q1 q' ⟨i.val, by omega⟩))
          (by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q0 q' ⟨i.val, by omega⟩))
          (by rw [pBase_R_mid cd i]; change lineFn q' ⟨i.val, by omega⟩ (Rpt cd i) ≤ 0; rw [lineFn_R1]; nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨i.val, by omega⟩])
          (by rw [pBase_L_mid cd i]; change 0 < lineFn q' ⟨i.val, by omega⟩ (Lpt cd i); rw [lineFn_L1]; exact mul_pos cd.hε_pos (cd.hsegLen_pos _))
          hwin
      · exact hwnot (by simp)
      · exact hwnot (by simp)
    · dsimp at hprev
      have hfin : (⟨i'.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨i.val, by omega⟩ := Fin.ext hprev
      rcases hwi' with rfl | rfl | rfl
      · -- w = L_i: lineFn i > 0 on w, ≤ 0 on T3
        apply not_mem_triClosed_of_affCross_pos (base := q' ⟨i.val, by omega⟩)
          (dir := q' ⟨i.val + 1, by omega⟩ - q' ⟨i.val, by omega⟩)
          (by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q1 q' ⟨i.val, by omega⟩))
          (by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q0 q' ⟨i.val, by omega⟩))
          (by rw [pBase_R_mid cd i]; change lineFn q' ⟨i.val, by omega⟩ (Rpt cd i) ≤ 0; rw [lineFn_R1]; nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨i.val, by omega⟩])
          (by rw [pBase_L_mid cd i']; change 0 < lineFn q' ⟨i.val, by omega⟩ (Lpt cd i')
              have hidx : (⟨i.val, by omega⟩ : Fin (k' + 1)) = ⟨i'.val + 1, by omega⟩ := Fin.ext hprev.symm
              rw [hidx, lineFn_L0]; exact mul_pos cd.hε_pos (cd.hsegLen_pos _))
          hwin
      · -- w = R_i: diagBotFn (Qi → Ri1) is < 0 on R_i, ≥ 0 on T3
        have hneg_diag : cross (pBase cd (cQ u v ⟨i.val, by omega⟩))
            (pBase cd (cR u v ⟨i.val + 1, by omega⟩)) (pBase cd (cR u v ⟨i'.val + 1, by omega⟩)) < 0 := by
          rw [cross_swap23]
          have hfin1 : (⟨i.val, by omega⟩ : Fin (k' + 2)) = ⟨i'.val + 1, by omega⟩ := Fin.ext hprev.symm
          have hfin2 : (⟨i.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨i'.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin1, hfin2]; linarith [(corridor_tris_pos cd hq'0 hq'1 i').2.2.2]
        apply not_mem_triClosed_of_affCross_neg (base := pBase cd (cQ u v ⟨i.val, by omega⟩))
          (dir := pBase cd (cR u v ⟨i.val + 1, by omega⟩) - pBase cd (cQ u v ⟨i.val, by omega⟩))
          (by unfold affCross; rw [← cross_eq_zero_sub, cross_cyclic, cross_cyclic]; exact le_of_lt hpos3)
          (by unfold affCross; simp [cross_zero_right])
          (by unfold affCross; exact le_of_eq (cross_zero_self _).symm)
          (by unfold affCross; rw [← cross_eq_zero_sub]; exact hneg_diag)
          hwin
      · rw [hfin] at hwnot; exact hwnot (by simp)
  -- T4: (Qi1, Ri1, Ri2) in cell i + 1
  have hT4 : IsEmptyTri (pBase cd) (EBase G u v)
      (cQ u v ⟨i.val + 1, by omega⟩) (cR u v ⟨i.val + 1, by omega⟩) (cR u v ⟨i.val + 2, by omega⟩) := by
    obtain ⟨he1, he2, he3⟩ := hmem_E (cQ u v ⟨i.val + 1, by omega⟩) (cR u v ⟨i.val + 1, by omega⟩)
      (cR u v ⟨i.val + 2, by omega⟩) (hsub_i _ _ _ (by intro e he; simp only [Finset.mem_union]; tauto))
    refine ⟨he1, he2, he3, hpos4, fun w hwnot hwin => ?_⟩
    obtain ⟨i', hnear, hwi'⟩ := hfilter_out ⟨i.val + 1, by omega⟩ _ _ _ hd_i1.1 hd_i1.2.2.2.2.1 hd_i1.2.2.2.2.2
      (fun hi0 => by dsimp at hi0; omega) (fun hik => by
        dsimp at hik
        have hfin : (⟨i.val + 2, by omega⟩ : Fin (k' + 2)) = ⟨k' + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hv_eq : cR (k' := k') u v ⟨i.val + 2, by omega⟩ = ⟨v.val, by omega⟩ := by
          rw [hfin]; apply Fin.ext; dsimp [cR, botBdry]; split_ifs <;> (try dsimp) <;> omega
        rw [← hv_eq]; simp) w hwnot hwin
    have hR2_nonpos : lineFn q' ⟨i.val + 1, by omega⟩ (pBase cd (cR u v ⟨i.val + 2, by omega⟩)) ≤ 0 := by
      by_cases hik : i.val + 2 = k' + 1
      · have hfin : (⟨i.val + 2, by omega⟩ : Fin (k' + 2)) = ⟨k' + 1, by omega⟩ := Fin.ext hik
        rw [hfin, pBase_R_last cd hq'1]
        have hfin2 : (⟨k' + 1, by omega⟩ : Fin (k' + 2)) = ⟨i.val + 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin2]; exact le_of_eq (lineFn_q1 q' ⟨i.val + 1, by omega⟩)
      · rw [pBase_R_mid cd ⟨i.val + 1, by omega⟩]
        have hline := lineFn_R1 cd ⟨i.val + 1, by omega⟩
        rw [hline]
        nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨i.val + 1, by omega⟩]
    rcases hnear with hnext | hsame
    · dsimp at hnext
      have hfin : (⟨i'.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨i.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rcases hwi' with rfl | rfl | rfl
      · -- w = L_{i+2}: lineFn (i+1) > 0 on w, ≤ 0 on T4
        apply not_mem_triClosed_of_affCross_pos (base := q' ⟨i.val + 1, by omega⟩)
          (dir := q' ⟨i.val + 2, by omega⟩ - q' ⟨i.val + 1, by omega⟩)
          (by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q0 q' ⟨i.val + 1, by omega⟩))
          (by rw [pBase_R_mid cd i]; change lineFn q' ⟨i.val + 1, by omega⟩ (Rpt cd i) ≤ 0; rw [lineFn_R0]; nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨i.val + 1, by omega⟩])
          hR2_nonpos
          (by rw [pBase_L_mid cd i']; change 0 < lineFn q' ⟨i.val + 1, by omega⟩ (Lpt cd i')
              have hidx : (⟨i.val + 1, by omega⟩ : Fin (k' + 1)) = ⟨i'.val, by omega⟩ := Fin.ext hnext.symm
              rw [hidx, lineFn_L1]; exact mul_pos cd.hε_pos (cd.hsegLen_pos _))
          hwin
      · rw [hfin] at hwnot; exact hwnot (by simp)
      · -- w = Q_{i+2}: diagBotFn (Qi1 → Ri2) is > 0 on Q_{i+2}, ≤ 0 on T4
        have hpos_diag : 0 < cross (pBase cd (cQ u v ⟨i.val + 1, by omega⟩))
            (pBase cd (cR u v ⟨i.val + 2, by omega⟩)) (pBase cd (cQ u v ⟨i'.val + 1, by omega⟩)) := by
          have hfin1 : (⟨i.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨i'.val, by omega⟩ := Fin.ext hnext.symm
          have hfin2 : (⟨i.val + 2, by omega⟩ : Fin (k' + 2)) = ⟨i'.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin1, hfin2, cross_cyclic, cross_cyclic]
          exact (corridor_tris_pos cd hq'0 hq'1 i').2.2.1
        apply not_mem_triClosed_of_affCross_pos (base := pBase cd (cQ u v ⟨i.val + 1, by omega⟩))
          (dir := pBase cd (cR u v ⟨i.val + 2, by omega⟩) - pBase cd (cQ u v ⟨i.val + 1, by omega⟩))
          (by unfold affCross; simp [cross_zero_right])
          (by unfold affCross; rw [← cross_eq_zero_sub, cross_swap23]; linarith)
          (by unfold affCross; exact le_of_eq (cross_zero_self _))
          (by unfold affCross; rw [← cross_eq_zero_sub]; exact hpos_diag)
          hwin
    · have hi'eq : i' = i := Fin.ext (by dsimp at hsame; omega); subst i'
      rcases hwi' with rfl | rfl | rfl
      · apply not_mem_triClosed_of_affCross_pos (base := q' ⟨i.val + 1, by omega⟩)
          (dir := q' ⟨i.val + 2, by omega⟩ - q' ⟨i.val + 1, by omega⟩)
          (by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q0 q' ⟨i.val + 1, by omega⟩))
          (by rw [pBase_R_mid cd i]; change lineFn q' ⟨i.val + 1, by omega⟩ (Rpt cd i) ≤ 0; rw [lineFn_R0]; nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨i.val + 1, by omega⟩])
          hR2_nonpos
          (by rw [pBase_L_mid cd i]; change 0 < lineFn q' ⟨i.val + 1, by omega⟩ (Lpt cd i); rw [lineFn_L0]; exact mul_pos cd.hε_pos (cd.hsegLen_pos _))
          hwin
      · exact hwnot (by simp)
      · exact hwnot (by simp)
  exact ⟨hT1, hT2, hT3, hT4⟩

private lemma disjoint_openSeg_of_shared_line {n : ℕ} {p : Fin n → E2} {base dir : E2}
    {a₁ b₁ a₂ b₂ s₁ s₂ : Fin n}
    (hne : ({a₁, b₁} : Finset (Fin n)) ≠ {a₂, b₂})
    (h1ne : a₁ ≠ b₁) (h2ne : a₂ ≠ b₂)
    (h1a : 0 ≤ affCross base dir (p a₁)) (h1b : 0 ≤ affCross base dir (p b₁))
    (h2a : affCross base dir (p a₂) ≤ 0) (h2b : affCross base dir (p b₂) ≤ 0)
    (hz1 : a₁ ∉ ({s₁, s₂} : Finset (Fin n)) ∨ b₁ ∉ ({s₁, s₂} : Finset (Fin n)) →
      0 < affCross base dir (p a₁) + affCross base dir (p b₁))
    (hz2 : a₂ ∉ ({s₁, s₂} : Finset (Fin n)) ∨ b₂ ∉ ({s₁, s₂} : Finset (Fin n)) →
      affCross base dir (p a₂) + affCross base dir (p b₂) < 0) :
    Disjoint (openSeg (p a₁) (p b₁)) (openSeg (p a₂) (p b₂)) := by
  by_cases h1in : a₁ ∈ ({s₁, s₂} : Finset (Fin n)) ∧ b₁ ∈ ({s₁, s₂} : Finset (Fin n))
  · by_cases h2in : a₂ ∈ ({s₁, s₂} : Finset (Fin n)) ∧ b₂ ∈ ({s₁, s₂} : Finset (Fin n))
    · exfalso
      have hs1 : ({a₁, b₁} : Finset (Fin n)) ⊆ {s₁, s₂} := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact h1in.1; exact h1in.2
      have hs2 : ({a₂, b₂} : Finset (Fin n)) ⊆ {s₁, s₂} := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact h2in.1; exact h2in.2
      have hc : ({s₁, s₂} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      have he1 : ({a₁, b₁} : Finset (Fin n)) = {s₁, s₂} :=
        Finset.eq_of_subset_of_card_le hs1 (by rw [Finset.card_pair h1ne]; exact hc)
      have he2 : ({a₂, b₂} : Finset (Fin n)) = {s₁, s₂} :=
        Finset.eq_of_subset_of_card_le hs2 (by rw [Finset.card_pair h2ne]; exact hc)
      exact hne (he1.trans he2.symm)
    · rw [not_and_or] at h2in
      exact disjoint_openSeg_of_affCross_nonneg_neg h1a h1b h2a h2b (hz2 h2in)
  · rw [not_and_or] at h1in
    exact disjoint_openSeg_of_affCross_pos_nonpos h1a h1b (hz1 h1in) h2a h2b

private lemma edge_in_tri_cases {n : ℕ} {a b x y z : Fin n}
    (h : ({a, b} : Finset (Fin n)) ∈ triEdges x y z) :
    ({a, b} : Finset (Fin n)) = {x, y} ∨ ({a, b} : Finset (Fin n)) = {y, z} ∨
      ({a, b} : Finset (Fin n)) = {z, x} := by
  simpa [triEdges] using h

private lemma edge_in_tri_endpoints {n : ℕ} {a b x y z : Fin n}
    (h : ({a, b} : Finset (Fin n)) ∈ triEdges x y z) :
    a ∈ ({x, y, z} : Finset (Fin n)) ∧ b ∈ ({x, y, z} : Finset (Fin n)) := by
  rcases edge_in_tri_cases h with he | he | he <;>
  · have ha : a ∈ ({a, b} : Finset (Fin n)) := Finset.mem_insert_self a {b}
    have hb : b ∈ ({a, b} : Finset (Fin n)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    rw [he] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    tauto

private lemma openSeg_subset_triClosed_of_triEdges {n : ℕ} (p : Fin n → E2) {a b x y z : Fin n}
    (hab : a ≠ b) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (h : ({a, b} : Finset (Fin n)) ∈ triEdges x y z) :
    openSeg (p a) (p b) ⊆ triClosed (p x) (p y) (p z) := by
  rcases edge_in_tri_cases h with he | he | he
  · rcases (pair_eq_pair_iff hab hxy).mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (openSeg_subset_closedSeg _ _).trans (closedSeg_subset_triClosed_12 _ _ _)
    · rw [openSeg_symm]; exact (openSeg_subset_closedSeg _ _).trans (closedSeg_subset_triClosed_12 _ _ _)
  · rcases (pair_eq_pair_iff hab hyz).mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (openSeg_subset_closedSeg _ _).trans (closedSeg_subset_triClosed_23 _ _ _)
    · rw [openSeg_symm]; exact (openSeg_subset_closedSeg _ _).trans (closedSeg_subset_triClosed_23 _ _ _)
  · rcases (pair_eq_pair_iff hab hzx).mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (openSeg_subset_closedSeg _ _).trans (closedSeg_subset_triClosed_31 _ _ _)
    · rw [openSeg_symm]; exact (openSeg_subset_closedSeg _ _).trans (closedSeg_subset_triClosed_31 _ _ _)

private lemma same_tri_edges_disjoint {n : ℕ} (p : Fin n → E2) {a₁ b₁ a₂ b₂ x y z : Fin n}
    (hpos : 0 < cross (p x) (p y) (p z))
    (h1ne : a₁ ≠ b₁) (h2ne : a₂ ≠ b₂) (hne : ({a₁, b₁} : Finset (Fin n)) ≠ {a₂, b₂})
    (h1 : ({a₁, b₁} : Finset (Fin n)) ∈ triEdges x y z)
    (h2 : ({a₂, b₂} : Finset (Fin n)) ∈ triEdges x y z) :
    Disjoint (openSeg (p a₁) (p b₁)) (openSeg (p a₂) (p b₂)) := by
  have hxy : x ≠ y := fun h => by subst h; unfold cross at hpos; linarith
  have hyz : y ≠ z := fun h => by subst h; unfold cross at hpos; linarith
  have hzx : z ≠ x := fun h => by subst h; unfold cross at hpos; linarith
  obtain ⟨hd12, hd23, hd31⟩ := openSeg_disjoint_of_tri hpos
  have norm_seg : ∀ {a b r s : Fin n}, a ≠ b → r ≠ s → ({a, b} : Finset (Fin n)) = {r, s} →
      openSeg (p a) (p b) = openSeg (p r) (p s) := fun hab hrs he => by
    rcases (pair_eq_pair_iff hab hrs).mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact openSeg_symm _ _
  rcases edge_in_tri_cases h1 with he1 | he1 | he1 <;>
    rcases edge_in_tri_cases h2 with he2 | he2 | he2
  · exact absurd (he1.trans he2.symm) hne
  · rw [norm_seg h1ne hxy he1, norm_seg h2ne hyz he2]; exact hd12
  · rw [norm_seg h1ne hxy he1, norm_seg h2ne hzx he2]; exact hd31.symm
  · rw [norm_seg h1ne hyz he1, norm_seg h2ne hxy he2]; exact hd12.symm
  · exact absurd (he1.trans he2.symm) hne
  · rw [norm_seg h1ne hyz he1, norm_seg h2ne hzx he2]; exact hd23
  · rw [norm_seg h1ne hzx he1, norm_seg h2ne hxy he2]; exact hd31
  · rw [norm_seg h1ne hzx he1, norm_seg h2ne hyz he2]; exact hd23.symm
  · exact absurd (he1.trans he2.symm) hne

/-- Unpack any corridor edge into `(j, tag, a, b, c)` where `tag ∈ Fin 4` (`0=T1, 1=T2, 2=T3, 3=T4`). -/
private lemma mem_E_corr_unpack {m k' : ℕ} {u v : Fin m} {e : Finset (Fin (m + 2 * k' + 0 + k'))}
    (he : e ∈ E_corr_base (k' := k') u v) :
    ∃ (j : Fin (k' + 1)) (tag : Fin 4) (x y z : Fin (m + 2 * k' + 0 + k')),
      e ∈ triEdges x y z ∧
      ((tag = 0 ∧ ∃ hj : j.val < k', x = cQ u v ⟨j.val, by omega⟩ ∧ y = cQ u v ⟨j.val + 1, by omega⟩ ∧ z = cL u v ⟨j.val + 1, by omega⟩) ∨
       (tag = 1 ∧ ∃ hj : 1 ≤ j.val, x = cQ u v ⟨j.val, by omega⟩ ∧ y = cL u v ⟨j.val + 1, by omega⟩ ∧ z = cL u v ⟨j.val, by omega⟩) ∨
       (tag = 2 ∧ ∃ hj : j.val < k', x = cQ u v ⟨j.val + 1, by omega⟩ ∧ y = cQ u v ⟨j.val, by omega⟩ ∧ z = cR u v ⟨j.val + 1, by omega⟩) ∨
       (tag = 3 ∧ ∃ hj : 1 ≤ j.val, x = cQ u v ⟨j.val, by omega⟩ ∧ y = cR u v ⟨j.val, by omega⟩ ∧ z = cR u v ⟨j.val + 1, by omega⟩)) := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
  simp only [Finset.mem_union] at hi
  rcases hi with ((h1 | h2) | h3) | h4
  · exact ⟨⟨i.val, by omega⟩, 0, _, _, _, h1, Or.inl ⟨rfl, i.isLt, rfl, rfl, rfl⟩⟩
  · exact ⟨⟨i.val + 1, by omega⟩, 1, _, _, _, h2, Or.inr (Or.inl ⟨rfl, by dsimp; omega, rfl, rfl, rfl⟩)⟩
  · exact ⟨⟨i.val, by omega⟩, 2, _, _, _, h3, Or.inr (Or.inr (Or.inl ⟨rfl, i.isLt, rfl, rfl, rfl⟩))⟩
  · exact ⟨⟨i.val + 1, by omega⟩, 3, _, _, _, h4, Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp; omega, rfl, rfl, rfl⟩))⟩

set_option maxHeartbeats 800000 in
private lemma EBase_isGood {m k' : ℕ} (hk' : 1 ≤ k') {G : SimpleGraph (Fin m)} {p : Fin m → E2}
    {u v : Fin m} (huv : u ≠ v) (hnuv : ¬ G.Adj u v)
    (hp_inj : Function.Injective (affineGraphMap (G := G) p))
    {q' : Fin (k' + 2) → E2} (cd : CorridorData m k' G p u v q')
    (hq'0 : q' 0 = p u) (hq'1 : q' (Fin.last (k' + 1)) = p v) :
    IsGoodEdgeSet (pBase cd) (EBase G u v) ∧
    ({⟨u.val, by omega⟩, ⟨v.val, by omega⟩} : Finset (Fin (m + 2 * k' + 0 + k'))) ∉ EBase G u v := by
  obtain ⟨hp_vert_inj, hG_no_vert, hG_disj⟩ := graph_edges_good hp_inj
  -- Helper: any unpacked corridor triangle has positive cross, is empty, and lies within M*ε of S j
  have htri_props : ∀ (j : Fin (k' + 1)) (tag : Fin 4) (x y z : Fin (m + 2 * k' + 0 + k')),
      ((tag = 0 ∧ ∃ hj : j.val < k', x = cQ u v ⟨j.val, by omega⟩ ∧ y = cQ u v ⟨j.val + 1, by omega⟩ ∧ z = cL u v ⟨j.val + 1, by omega⟩) ∨
       (tag = 1 ∧ ∃ hj : 1 ≤ j.val, x = cQ u v ⟨j.val, by omega⟩ ∧ y = cL u v ⟨j.val + 1, by omega⟩ ∧ z = cL u v ⟨j.val, by omega⟩) ∨
       (tag = 2 ∧ ∃ hj : j.val < k', x = cQ u v ⟨j.val + 1, by omega⟩ ∧ y = cQ u v ⟨j.val, by omega⟩ ∧ z = cR u v ⟨j.val + 1, by omega⟩) ∨
       (tag = 3 ∧ ∃ hj : 1 ≤ j.val, x = cQ u v ⟨j.val, by omega⟩ ∧ y = cR u v ⟨j.val, by omega⟩ ∧ z = cR u v ⟨j.val + 1, by omega⟩)) →
      IsEmptyTri (pBase cd) (EBase G u v) x y z ∧
      (∀ q ∈ triClosed (pBase cd x) (pBase cd y) (pBase cd z),
        ∃ z' ∈ closedSeg (q' ⟨j.val, by omega⟩) (q' ⟨j.val + 1, by omega⟩), ‖q - z'‖ ≤ cd.M * cd.ε) := by
    intro j tag x y z hcase
    have hd := cell_vert_dist_S cd hq'0 hq'1 j
    rcases hcase with ⟨_, hj, rfl, rfl, rfl⟩ | ⟨_, hj, rfl, rfl, rfl⟩ | ⟨_, hj, rfl, rfl, rfl⟩ | ⟨_, hj, rfl, rfl, rfl⟩
    · exact ⟨(corridor_tris_empty cd hq'0 hq'1 ⟨j.val, hj⟩).1,
        fun q hq => triClosed_dist_to_closedSeg hq hd.1 hd.2.1 hd.2.2.2.1⟩
    · have h1 : (⟨j.val, by omega⟩ : Fin (k' + 2)) = ⟨(j.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨j.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨(j.val - 1) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      refine ⟨by rw [h1, h2]; exact (corridor_tris_empty cd hq'0 hq'1 ⟨j.val - 1, by omega⟩).2.1,
        fun q hq => triClosed_dist_to_closedSeg hq hd.1 hd.2.2.2.1 hd.2.2.1⟩
    · exact ⟨(corridor_tris_empty cd hq'0 hq'1 ⟨j.val, hj⟩).2.2.1,
        fun q hq => triClosed_dist_to_closedSeg hq hd.2.1 hd.1 hd.2.2.2.2.2⟩
    · have h1 : (⟨j.val, by omega⟩ : Fin (k' + 2)) = ⟨(j.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨j.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨(j.val - 1) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      refine ⟨by rw [h1, h2]; exact (corridor_tris_empty cd hq'0 hq'1 ⟨j.val - 1, by omega⟩).2.2.2,
        fun q hq => triClosed_dist_to_closedSeg hq hd.1 hd.2.2.2.2.1 hd.2.2.2.2.2⟩
  have hmem_EG : ∀ a b : Fin (m + 2 * k' + 0 + k'),
      ({a, b} : Finset _) ∈ E_G_base (k' := k') G ↔
      ∃ a' b' : Fin m, G.Adj a' b' ∧ a = ⟨a'.val, by omega⟩ ∧ b = ⟨b'.val, by omega⟩ := by
    intro a b; constructor
    · intro h
      obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_image.mp h
      have hadj : G.Adj x y := (Finset.mem_filter.mp hxy).2
      have hxy_ne : (⟨x.val, by omega⟩ : Fin (m + 2 * k' + 0 + k')) ≠ ⟨y.val, by omega⟩ :=
        fun hh => hadj.ne (Fin.ext (by have := congrArg Fin.val hh; exact this))
      have hab_ne : a ≠ b := by
        intro hh; subst hh
        have hc := congrArg Finset.card heq
        simp [Finset.card_pair hxy_ne] at hc
      rcases (pair_eq_pair_iff hxy_ne hab_ne).mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x, y, hadj, rfl, rfl⟩
      · exact ⟨y, x, hadj.symm, rfl, rfl⟩
    · rintro ⟨a', b', hadj, rfl, rfl⟩
      exact Finset.mem_image.mpr ⟨(a', b'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  have hcQ_val : ∀ x : Fin (k' + 2), (cQ (k' := k') u v x).val =
      if x.val = 0 then u.val else if x.val = k' + 1 then v.val else m + 2 * k' + (x.val - 1) := by
    intro x; dsimp only [cQ, polyVert]; split_ifs <;> rfl
  have hcL_val : ∀ x : Fin (k' + 2), (cL (k' := k') u v x).val =
      if x.val = 0 then u.val else if x.val = k' + 1 then v.val else m + (x.val - 1) := by
    intro x; dsimp only [cL, topBdry]; split_ifs <;> rfl
  have hcR_val : ∀ x : Fin (k' + 2), (cR (k' := k') u v x).val =
      if x.val = 0 then u.val else if x.val = k' + 1 then v.val else m + k' + (x.val - 1) := by
    intro x; dsimp only [cR, botBdry]; split_ifs <;> rfl
  have hQL_ne_mid : ∀ i : Fin k', cQ (k' := k') u v ⟨i.val + 1, by omega⟩ ≠ cL (k' := k') u v ⟨i.val + 1, by omega⟩ := fun i h => by
    have hv := congrArg Fin.val h; rw [hcQ_val, hcL_val] at hv; dsimp at hv; split_ifs at hv <;> omega
  have hQR_ne_mid : ∀ i : Fin k', cQ (k' := k') u v ⟨i.val + 1, by omega⟩ ≠ cR (k' := k') u v ⟨i.val + 1, by omega⟩ := fun i h => by
    have hv := congrArg Fin.val h; rw [hcQ_val, hcR_val] at hv; dsimp at hv; split_ifs at hv <;> omega
  have hLR_ne_any : ∀ (i : Fin k') (x : Fin (k' + 2)),
      cL (k' := k') u v ⟨i.val + 1, by omega⟩ ≠ cR (k' := k') u v x ∧
      cR (k' := k') u v ⟨i.val + 1, by omega⟩ ≠ cL (k' := k') u v x ∧
      cL (k' := k') u v ⟨i.val + 1, by omega⟩ ≠ cQ (k' := k') u v x ∧
      cR (k' := k') u v ⟨i.val + 1, by omega⟩ ≠ cQ (k' := k') u v x := by
    intro i x; have := u.isLt; have := v.isLt
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have hv := congrArg Fin.val h; rw [hcL_val, hcR_val] at hv; dsimp at hv; split_ifs at hv <;> omega
    · have hv := congrArg Fin.val h; rw [hcR_val, hcL_val] at hv; dsimp at hv; split_ifs at hv <;> omega
    · have hv := congrArg Fin.val h; rw [hcL_val, hcQ_val] at hv; dsimp at hv; split_ifs at hv <;> omega
    · have hv := congrArg Fin.val h; rw [hcR_val, hcQ_val] at hv; dsimp at hv; split_ifs at hv <;> omega
  have hcard_EBase : ∀ e ∈ EBase (k' := k') G u v, e.card = 2 := by
    intro e he
    rcases Finset.mem_union.mp he with hG | hC
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hG
      exact Finset.card_pair fun h => (Finset.mem_filter.mp hab).2.ne (Fin.ext (by have := congrArg Fin.val h; exact this))
    · obtain ⟨j, tag, x, y, z, htri, hcase⟩ := mem_E_corr_unpack hC
      have hpos := (htri_props j tag x y z hcase).1.2.2.2.1
      have hxy : x ≠ y := fun h => by subst h; unfold cross at hpos; linarith
      have hyz : y ≠ z := fun h => by subst h; unfold cross at hpos; linarith
      have hzx : z ≠ x := fun h => by subst h; unfold cross at hpos; linarith
      simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at htri
      rcases htri with rfl | rfl | rfl
      · exact Finset.card_pair hxy
      · exact Finset.card_pair hyz
      · exact Finset.card_pair hzx
  have hpair_ne : ∀ a b : Fin (m + 2 * k' + 0 + k'), ({a, b} : Finset _) ∈ EBase G u v → a ≠ b :=
    fun a b h hab => by subst hab; have := hcard_EBase _ h; simp at this
  -- Show {u, v} ∉ EBase G u v
  have huv_not : ({⟨u.val, by omega⟩, ⟨v.val, by omega⟩} : Finset (Fin (m + 2 * k' + 0 + k'))) ∉ EBase G u v := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hG | hC
    · obtain ⟨a', b', hadj, ha, hb⟩ := (hmem_EG _ _).mp hG
      have : a' = u ∧ b' = v := ⟨Fin.ext (by have := congrArg Fin.val ha.symm; exact this),
        Fin.ext (by have := congrArg Fin.val hb.symm; exact this)⟩
      exact hnuv (this.1 ▸ this.2 ▸ hadj)
    · obtain ⟨j, tag, x, y, z, htri, hcase⟩ := mem_E_corr_unpack hC
      obtain ⟨hu_in, hv_in⟩ := edge_in_tri_endpoints htri
      -- Every unpacked triangle has at most one of u, v (since k' ≥ 1)
      have hnot_both : ¬ ((⟨u.val, by omega⟩ : Fin _) ∈ ({x, y, z} : Finset _) ∧
          (⟨v.val, by omega⟩ : Fin _) ∈ ({x, y, z} : Finset _)) := by
        rintro ⟨hu1, hv1⟩
        have hu_lt := u.isLt; have hv_lt := v.isLt
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1
        rcases hcase with ⟨_, hj, rfl, rfl, rfl⟩ | ⟨_, hj, rfl, rfl, rfl⟩ | ⟨_, hj, rfl, rfl, rfl⟩ | ⟨_, hj, rfl, rfl, rfl⟩
        · rcases hv1 with h | h | h <;> (have hv := congrArg Fin.val h; (first | rw [hcQ_val] at hv | rw [hcL_val] at hv); dsimp at hv; split_ifs at hv <;> first | exact huv (Fin.ext hv.symm) | omega)
        · rcases hu1 with h | h | h <;> (have hu := congrArg Fin.val h; (first | rw [hcQ_val] at hu | rw [hcL_val] at hu); dsimp at hu; split_ifs at hu <;> first | exact huv (Fin.ext hu) | omega)
        · rcases hv1 with h | h | h <;> (have hv := congrArg Fin.val h; (first | rw [hcQ_val] at hv | rw [hcR_val] at hv); dsimp at hv; split_ifs at hv <;> first | exact huv (Fin.ext hv.symm) | omega)
        · rcases hu1 with h | h | h <;> (have hu := congrArg Fin.val h; (first | rw [hcQ_val] at hu | rw [hcR_val] at hu); dsimp at hu; split_ifs at hu <;> first | exact huv (Fin.ext hu) | omega)
      exact hnot_both ⟨hu_in, hv_in⟩
  -- Helper: G-edge disjoint from any corridor triangle
  have hG_disj_corr : ∀ (a' b' : Fin m) (j : Fin (k' + 1)) (tag : Fin 4) (x y z : Fin (m + 2 * k' + 0 + k')),
      G.Adj a' b' →
      ((tag = 0 ∧ ∃ hj : j.val < k', x = cQ u v ⟨j.val, by omega⟩ ∧ y = cQ u v ⟨j.val + 1, by omega⟩ ∧ z = cL u v ⟨j.val + 1, by omega⟩) ∨
       (tag = 1 ∧ ∃ hj : 1 ≤ j.val, x = cQ u v ⟨j.val, by omega⟩ ∧ y = cL u v ⟨j.val + 1, by omega⟩ ∧ z = cL u v ⟨j.val, by omega⟩) ∨
       (tag = 2 ∧ ∃ hj : j.val < k', x = cQ u v ⟨j.val + 1, by omega⟩ ∧ y = cQ u v ⟨j.val, by omega⟩ ∧ z = cR u v ⟨j.val + 1, by omega⟩) ∨
       (tag = 3 ∧ ∃ hj : 1 ≤ j.val, x = cQ u v ⟨j.val, by omega⟩ ∧ y = cR u v ⟨j.val, by omega⟩ ∧ z = cR u v ⟨j.val + 1, by omega⟩)) →
      Disjoint (openSeg (p a') (p b')) (triClosed (pBase cd x) (pBase cd y) (pBase cd z)) := by
    intro a' b' j tag x y z hadj hcase
    rw [Set.disjoint_left]; intro q hq_op hq_tri
    by_cases hfar : ¬ ((a' = u ∨ b' = u) ∧ j.val = 0) ∧ ¬ ((a' = v ∨ b' = v) ∧ j.val = k')
    · obtain ⟨z', hz'S, hdz⟩ := (htri_props j tag x y z hcase).2 q hq_tri
      have hgt := cd.hdist_edge a' b' j hadj hfar.1 hfar.2 q (openSeg_subset_closedSeg _ _ hq_op) z' hz'S
      linarith
    · push Not at hfar
      by_cases hu_case : (a' = u ∨ b' = u) ∧ j.val = 0
      · obtain ⟨hab_u, hj0⟩ := hu_case
        have ⟨b, hub, hq_ub⟩ : ∃ b : Fin m, G.Adj u b ∧ q ∈ openSeg (p u) (p b) := by
          rcases hab_u with rfl | rfl
          · exact ⟨b', hadj, hq_op⟩
          · exact ⟨a', hadj.symm, by rwa [openSeg_symm]⟩
        obtain ⟨hw1, hw2⟩ := wedge_u_disj hk' cd hp_vert_inj hq'0 hub hq_ub
        rcases hcase with ⟨_, hj, rfl, rfl, rfl⟩ | ⟨_, hj, rfl, rfl, rfl⟩ | ⟨_, hj, rfl, rfl, rfl⟩ | ⟨_, hj, rfl, rfl, rfl⟩
        · have hj0' : (⟨j.val, by omega⟩ : Fin (k' + 2)) = 0 := Fin.ext hj0
          have hj1' : (⟨j.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨1, by omega⟩ := Fin.ext (by simp [hj0])
          have hfin0 : (⟨j.val, hj⟩ : Fin k') = ⟨0, hk'⟩ := Fin.ext hj0
          rw [pBase_Q cd hq'0 hq'1, pBase_Q cd hq'0 hq'1, pBase_L_mid cd ⟨j.val, hj⟩, hj0', hq'0, hj1', hfin0] at hq_tri
          exact hw1 hq_tri
        · omega
        · have hj0' : (⟨j.val, by omega⟩ : Fin (k' + 2)) = 0 := Fin.ext hj0
          have hj1' : (⟨j.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨1, by omega⟩ := Fin.ext (by simp [hj0])
          have hfin0 : (⟨j.val, hj⟩ : Fin k') = ⟨0, hk'⟩ := Fin.ext hj0
          rw [pBase_Q cd hq'0 hq'1, pBase_Q cd hq'0 hq'1, pBase_R_mid cd ⟨j.val, hj⟩, hj0', hq'0, hj1', hfin0] at hq_tri
          exact hw2 hq_tri
        · omega
      · have hv_case : (a' = v ∨ b' = v) ∧ j.val = k' := hfar (fun h1 h2 => hu_case ⟨h1, h2⟩)
        obtain ⟨hab_v, hjk⟩ := hv_case
        have ⟨b, hvb, hq_vb⟩ : ∃ b : Fin m, G.Adj v b ∧ q ∈ openSeg (p v) (p b) := by
          rcases hab_v with rfl | rfl
          · exact ⟨b', hadj, hq_op⟩
          · exact ⟨a', hadj.symm, by rwa [openSeg_symm]⟩
        obtain ⟨hw1, hw2⟩ := wedge_v_disj hk' cd hp_vert_inj hq'1 hvb hq_vb
        rcases hcase with ⟨_, hj, rfl, rfl, rfl⟩ | ⟨_, hj, rfl, rfl, rfl⟩ | ⟨_, hj, rfl, rfl, rfl⟩ | ⟨_, hj, rfl, rfl, rfl⟩
        · omega
        · have hjk' : (⟨j.val, by omega⟩ : Fin (k' + 2)) = ⟨k', by omega⟩ := Fin.ext hjk
          have hjk1 : (⟨j.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨k' + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hfinL : (⟨j.val, by omega⟩ : Fin (k' + 2)) = ⟨(k' - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [pBase_Q cd hq'0 hq'1, hjk1, pBase_L_last cd hq'1, show q' ⟨k' + 1, by omega⟩ = p v from hq'1,
            hfinL, pBase_L_mid cd ⟨k' - 1, by omega⟩, show (⟨(k' - 1) + 1, by omega⟩ : Fin (k' + 2)) = ⟨k', by omega⟩ from Fin.ext (by dsimp; omega)] at hq_tri
          exact hw1 hq_tri
        · omega
        · have hjk' : (⟨j.val, by omega⟩ : Fin (k' + 2)) = ⟨k', by omega⟩ := Fin.ext hjk
          have hjk1 : (⟨j.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨k' + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hfinR : (⟨j.val, by omega⟩ : Fin (k' + 2)) = ⟨(k' - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [pBase_Q cd hq'0 hq'1, hjk1, pBase_R_last cd hq'1, show q' ⟨k' + 1, by omega⟩ = p v from hq'1,
            hfinR, pBase_R_mid cd ⟨k' - 1, by omega⟩, show (⟨(k' - 1) + 1, by omega⟩ : Fin (k' + 2)) = ⟨k', by omega⟩ from Fin.ext (by dsimp; omega)] at hq_tri
          exact hw2 hq_tri
  -- Helper: two distinct corridor edges are disjoint
  have hcorr_disj_corr : ∀ (a₁ b₁ a₂ b₂ : Fin (m + 2 * k' + 0 + k')),
      ({a₁, b₁} : Finset _) ∈ E_corr_base (k' := k') u v →
      ({a₂, b₂} : Finset _) ∈ E_corr_base (k' := k') u v →
      ({a₁, b₁} : Finset _) ≠ {a₂, b₂} →
      Disjoint (openSeg (pBase cd a₁) (pBase cd b₁)) (openSeg (pBase cd a₂) (pBase cd b₂)) := by
    intro a₁ b₁ a₂ b₂ h1 h2 hne
    have h1ne : a₁ ≠ b₁ := hpair_ne a₁ b₁ (Finset.mem_union_right _ h1)
    have h2ne : a₂ ≠ b₂ := hpair_ne a₂ b₂ (Finset.mem_union_right _ h2)
    obtain ⟨j₁, tag₁, x₁, y₁, z₁, htri₁, hcase₁⟩ := mem_E_corr_unpack h1
    obtain ⟨j₂, tag₂, x₂, y₂, z₂, htri₂, hcase₂⟩ := mem_E_corr_unpack h2
    have hpos₁ := (htri_props j₁ tag₁ x₁ y₁ z₁ hcase₁).1.2.2.2.1
    have hpos₂ := (htri_props j₂ tag₂ x₂ y₂ z₂ hcase₂).1.2.2.2.1
    have hne1 : x₁ ≠ y₁ ∧ y₁ ≠ z₁ ∧ z₁ ≠ x₁ :=
      ⟨fun h => by subst h; unfold cross at hpos₁; linarith,
       fun h => by subst h; unfold cross at hpos₁; linarith,
       fun h => by subst h; unfold cross at hpos₁; linarith⟩
    have hne2 : x₂ ≠ y₂ ∧ y₂ ≠ z₂ ∧ z₂ ≠ x₂ :=
      ⟨fun h => by subst h; unfold cross at hpos₂; linarith,
       fun h => by subst h; unfold cross at hpos₂; linarith,
       fun h => by subst h; unfold cross at hpos₂; linarith⟩
    have hsub₁ := openSeg_subset_triClosed_of_triEdges (pBase cd) h1ne hne1.1 hne1.2.1 hne1.2.2 htri₁
    have hsub₂ := openSeg_subset_triClosed_of_triEdges (pBase cd) h2ne hne2.1 hne2.2.1 hne2.2.2 htri₂
    -- Subcase A: non-adjacent cells |j₁ - j₂| ≥ 2
    by_cases hgap1 : j₁.val + 2 ≤ j₂.val
    · rw [Set.disjoint_left]; intro q hq1 hq2
      obtain ⟨z₁', hz₁'S, hd1⟩ := (htri_props j₁ tag₁ x₁ y₁ z₁ hcase₁).2 q (hsub₁ hq1)
      obtain ⟨z₂', hz₂'S, hd2⟩ := (htri_props j₂ tag₂ x₂ y₂ z₂ hcase₂).2 q (hsub₂ hq2)
      have hgt := cd.hdist_nonadj j₁ j₂ hgap1 z₁' hz₁'S z₂' hz₂'S
      have htri : ‖z₁' - z₂'‖ ≤ ‖q - z₁'‖ + ‖q - z₂'‖ := by
        have : z₁' - z₂' = -(q - z₁') + (q - z₂') := by abel
        rw [this]; exact le_trans (norm_add_le _ _) (by rw [norm_neg])
      linarith
    · by_cases hgap2 : j₂.val + 2 ≤ j₁.val
      · rw [Set.disjoint_left]; intro q hq1 hq2
        obtain ⟨z₁', hz₁'S, hd1⟩ := (htri_props j₁ tag₁ x₁ y₁ z₁ hcase₁).2 q (hsub₁ hq1)
        obtain ⟨z₂', hz₂'S, hd2⟩ := (htri_props j₂ tag₂ x₂ y₂ z₂ hcase₂).2 q (hsub₂ hq2)
        have hgt := cd.hdist_nonadj j₂ j₁ hgap2 z₂' hz₂'S z₁' hz₁'S
        have htri : ‖z₂' - z₁'‖ ≤ ‖q - z₂'‖ + ‖q - z₁'‖ := by
          have : z₂' - z₁' = -(q - z₂') + (q - z₁') := by abel
          rw [this]; exact le_trans (norm_add_le _ _) (by rw [norm_neg])
        linarith
      · -- Subcase B: adjacent cells (j₂ = j₁ + 1 or j₁ = j₂ + 1)
        have hadj_helper : ∀ (i : Fin k') (aL bL aR bR : Fin (m + 2 * k' + 0 + k'))
            (tagL tagR : Fin 4) (xL yL zL xR yR zR : Fin (m + 2 * k' + 0 + k')),
            aL ≠ bL → aR ≠ bR → ({aL, bL} : Finset _) ≠ {aR, bR} →
            ({aL, bL} : Finset _) ∈ triEdges xL yL zL →
            ({aR, bR} : Finset _) ∈ triEdges xR yR zR →
            ((tagL = 0 ∧ ∃ hj : i.val < k', xL = cQ u v ⟨i.val, by omega⟩ ∧ yL = cQ u v ⟨i.val + 1, by omega⟩ ∧ zL = cL u v ⟨i.val + 1, by omega⟩) ∨
             (tagL = 1 ∧ ∃ hj : 1 ≤ i.val, xL = cQ u v ⟨i.val, by omega⟩ ∧ yL = cL u v ⟨i.val + 1, by omega⟩ ∧ zL = cL u v ⟨i.val, by omega⟩) ∨
             (tagL = 2 ∧ ∃ hj : i.val < k', xL = cQ u v ⟨i.val + 1, by omega⟩ ∧ yL = cQ u v ⟨i.val, by omega⟩ ∧ zL = cR u v ⟨i.val + 1, by omega⟩) ∨
             (tagL = 3 ∧ ∃ hj : 1 ≤ i.val, xL = cQ u v ⟨i.val, by omega⟩ ∧ yL = cR u v ⟨i.val, by omega⟩ ∧ zL = cR u v ⟨i.val + 1, by omega⟩)) →
            ((tagR = 0 ∧ ∃ hj : i.val + 1 < k', xR = cQ u v ⟨i.val + 1, by omega⟩ ∧ yR = cQ u v ⟨i.val + 2, by omega⟩ ∧ zR = cL u v ⟨i.val + 2, by omega⟩) ∨
             (tagR = 1 ∧ ∃ hj : 1 ≤ i.val + 1, xR = cQ u v ⟨i.val + 1, by omega⟩ ∧ yR = cL u v ⟨i.val + 2, by omega⟩ ∧ zR = cL u v ⟨i.val + 1, by omega⟩) ∨
             (tagR = 2 ∧ ∃ hj : i.val + 1 < k', xR = cQ u v ⟨i.val + 2, by omega⟩ ∧ yR = cQ u v ⟨i.val + 1, by omega⟩ ∧ zR = cR u v ⟨i.val + 2, by omega⟩) ∨
             (tagR = 3 ∧ ∃ hj : 1 ≤ i.val + 1, xR = cQ u v ⟨i.val + 1, by omega⟩ ∧ yR = cR u v ⟨i.val + 1, by omega⟩ ∧ zR = cR u v ⟨i.val + 2, by omega⟩)) →
            Disjoint (openSeg (pBase cd aL) (pBase cd bL)) (openSeg (pBase cd aR) (pBase cd bR)) := by
          intro i aL bL aR bR tagL tagR xL yL zL xR yR zR hLne hRne hLRne heL heR hcL hcR
          have hm0 := miterFn_zero_at_bend cd i
          have hmL := miterFn_pos_left cd hq'0 i
          have hmR := miterFn_neg_right cd hq'1 i
          have hL_nonneg : ∀ w ∈ ({xL, yL, zL} : Finset _), 0 ≤ miterFn cd i (pBase cd w) ∧
              (w ≠ cQ u v ⟨i.val + 1, by omega⟩ → w ≠ cL u v ⟨i.val + 1, by omega⟩ →
                w ≠ cR u v ⟨i.val + 1, by omega⟩ → 0 < miterFn cd i (pBase cd w)) := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hcL with ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩ <;>
            · rcases hw with rfl | rfl | rfl <;>
              first
              | exact ⟨le_of_lt hmL.1, fun _ _ _ => hmL.1⟩
              | exact ⟨le_of_lt hmL.2.1, fun _ _ _ => hmL.2.1⟩
              | exact ⟨le_of_lt hmL.2.2, fun _ _ _ => hmL.2.2⟩
              | exact ⟨by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq hm0.1.symm, fun h _ _ => absurd rfl h⟩
              | exact ⟨by rw [pBase_L_mid]; exact le_of_eq hm0.2.1.symm, fun _ h _ => absurd rfl h⟩
              | exact ⟨by rw [pBase_R_mid]; exact le_of_eq hm0.2.2.symm, fun _ _ h => absurd rfl h⟩
          have hR_nonpos : ∀ w ∈ ({xR, yR, zR} : Finset _), miterFn cd i (pBase cd w) ≤ 0 ∧
              (w ≠ cQ u v ⟨i.val + 1, by omega⟩ → w ≠ cL u v ⟨i.val + 1, by omega⟩ →
                w ≠ cR u v ⟨i.val + 1, by omega⟩ → miterFn cd i (pBase cd w) < 0) := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hcR with ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩ <;>
            · rcases hw with rfl | rfl | rfl <;>
              first
              | exact ⟨le_of_lt hmR.1, fun _ _ _ => hmR.1⟩
              | exact ⟨le_of_lt hmR.2.1, fun _ _ _ => hmR.2.1⟩
              | exact ⟨le_of_lt hmR.2.2, fun _ _ _ => hmR.2.2⟩
              | exact ⟨by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq hm0.1, fun h _ _ => absurd rfl h⟩
              | exact ⟨by rw [pBase_L_mid]; exact le_of_eq hm0.2.1, fun _ h _ => absurd rfl h⟩
              | exact ⟨by rw [pBase_R_mid]; exact le_of_eq hm0.2.2, fun _ _ h => absurd rfl h⟩
          obtain ⟨haL, hbL⟩ := edge_in_tri_endpoints heL
          obtain ⟨haR, hbR⟩ := edge_in_tri_endpoints heR
          by_cases hLpos : 0 < miterFn cd i (pBase cd aL) + miterFn cd i (pBase cd bL)
          · exact disjoint_openSeg_of_affCross_pos_nonpos (hL_nonneg aL haL).1 (hL_nonneg bL hbL).1 hLpos
              (hR_nonpos aR haR).1 (hR_nonpos bR hbR).1
          · by_cases hRneg : miterFn cd i (pBase cd aR) + miterFn cd i (pBase cd bR) < 0
            · exact disjoint_openSeg_of_affCross_nonneg_neg (hL_nonneg aL haL).1 (hL_nonneg bL hbL).1
                (hR_nonpos aR haR).1 (hR_nonpos bR hbR).1 hRneg
            · -- Both edges lie on the miter line `{Q_{i+1}, L_{i+1}, R_{i+1}}`, so one is {Q, L} and the other is {Q, R}
              have hL_bd : ({aL, bL} : Finset _) = {cQ u v ⟨i.val + 1, by omega⟩, cL u v ⟨i.val + 1, by omega⟩} ∨
                  ({aL, bL} : Finset _) = {cQ u v ⟨i.val + 1, by omega⟩, cR u v ⟨i.val + 1, by omega⟩} := by
                have haL0 : aL = cQ u v ⟨i.val + 1, by omega⟩ ∨ aL = cL u v ⟨i.val + 1, by omega⟩ ∨ aL = cR u v ⟨i.val + 1, by omega⟩ := by
                  by_contra hn; push Not at hn; linarith [(hL_nonneg aL haL).2 hn.1 hn.2.1 hn.2.2, (hL_nonneg bL hbL).1]
                have hbL0 : bL = cQ u v ⟨i.val + 1, by omega⟩ ∨ bL = cL u v ⟨i.val + 1, by omega⟩ ∨ bL = cR u v ⟨i.val + 1, by omega⟩ := by
                  by_contra hn; push Not at hn; linarith [(hL_nonneg bL hbL).2 hn.1 hn.2.1 hn.2.2, (hL_nonneg aL haL).1]
                have hnotLR : ¬ (cL (k' := k') u v ⟨i.val + 1, by omega⟩ ∈ ({xL, yL, zL} : Finset _) ∧
                    cR (k' := k') u v ⟨i.val + 1, by omega⟩ ∈ ({xL, yL, zL} : Finset _)) := by
                  rintro ⟨h1', h2'⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at h1' h2'
                  rcases hcL with ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩
                  · rcases h2' with h | h | h
                    · exact (hLR_ne_any i _).2.2.2 h
                    · exact (hLR_ne_any i _).2.2.2 h
                    · exact (hLR_ne_any i _).2.1 h
                  · rcases h2' with h | h | h
                    · exact (hLR_ne_any i _).2.2.2 h
                    · exact (hLR_ne_any i _).2.1 h
                    · exact (hLR_ne_any i _).2.1 h
                  · rcases h1' with h | h | h
                    · exact (hLR_ne_any i _).2.2.1 h
                    · exact (hLR_ne_any i _).2.2.1 h
                    · exact (hLR_ne_any i _).1 h
                  · rcases h1' with h | h | h
                    · exact (hLR_ne_any i _).2.2.1 h
                    · exact (hLR_ne_any i _).1 h
                    · exact (hLR_ne_any i _).1 h
                rcases haL0 with rfl | rfl | rfl <;> rcases hbL0 with rfl | rfl | rfl
                · exact absurd rfl hLne
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact Or.inl (Finset.pair_comm _ _)
                · exact absurd rfl hLne
                · exact absurd ⟨haL, hbL⟩ hnotLR
                · exact Or.inr (Finset.pair_comm _ _)
                · exact absurd ⟨hbL, haL⟩ hnotLR
                · exact absurd rfl hLne
              have hR_bd : ({aR, bR} : Finset _) = {cQ u v ⟨i.val + 1, by omega⟩, cL u v ⟨i.val + 1, by omega⟩} ∨
                  ({aR, bR} : Finset _) = {cQ u v ⟨i.val + 1, by omega⟩, cR u v ⟨i.val + 1, by omega⟩} := by
                have haR0 : aR = cQ u v ⟨i.val + 1, by omega⟩ ∨ aR = cL u v ⟨i.val + 1, by omega⟩ ∨ aR = cR u v ⟨i.val + 1, by omega⟩ := by
                  by_contra hn; push Not at hn; linarith [(hR_nonpos aR haR).2 hn.1 hn.2.1 hn.2.2, (hR_nonpos bR hbR).1]
                have hbR0 : bR = cQ u v ⟨i.val + 1, by omega⟩ ∨ bR = cL u v ⟨i.val + 1, by omega⟩ ∨ bR = cR u v ⟨i.val + 1, by omega⟩ := by
                  by_contra hn; push Not at hn; linarith [(hR_nonpos bR hbR).2 hn.1 hn.2.1 hn.2.2, (hR_nonpos aR haR).1]
                have hnotLR : ¬ (cL (k' := k') u v ⟨i.val + 1, by omega⟩ ∈ ({xR, yR, zR} : Finset _) ∧
                    cR (k' := k') u v ⟨i.val + 1, by omega⟩ ∈ ({xR, yR, zR} : Finset _)) := by
                  rintro ⟨h1', h2'⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at h1' h2'
                  rcases hcR with ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩
                  · rcases h2' with h | h | h
                    · exact (hLR_ne_any i _).2.2.2 h
                    · exact (hLR_ne_any i _).2.2.2 h
                    · exact (hLR_ne_any i _).2.1 h
                  · rcases h2' with h | h | h
                    · exact (hLR_ne_any i _).2.2.2 h
                    · exact (hLR_ne_any i _).2.1 h
                    · exact (hLR_ne_any i _).2.1 h
                  · rcases h1' with h | h | h
                    · exact (hLR_ne_any i _).2.2.1 h
                    · exact (hLR_ne_any i _).2.2.1 h
                    · exact (hLR_ne_any i _).1 h
                  · rcases h1' with h | h | h
                    · exact (hLR_ne_any i _).2.2.1 h
                    · exact (hLR_ne_any i _).1 h
                    · exact (hLR_ne_any i _).1 h
                rcases haR0 with rfl | rfl | rfl <;> rcases hbR0 with rfl | rfl | rfl
                · exact absurd rfl hRne
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact Or.inl (Finset.pair_comm _ _)
                · exact absurd rfl hRne
                · exact absurd ⟨haR, hbR⟩ hnotLR
                · exact Or.inr (Finset.pair_comm _ _)
                · exact absurd ⟨hbR, haR⟩ hnotLR
                · exact absurd rfl hRne
              have hQL_ne := hQL_ne_mid i
              have hQR_ne := hQR_ne_mid i
              have hQL_disj_QR : Disjoint
                  (openSeg (pBase cd (cQ u v ⟨i.val + 1, by omega⟩)) (pBase cd (cL u v ⟨i.val + 1, by omega⟩)))
                  (openSeg (pBase cd (cQ u v ⟨i.val + 1, by omega⟩)) (pBase cd (cR u v ⟨i.val + 1, by omega⟩))) := by
                apply disjoint_openSeg_of_affCross_pos_nonpos (base := q' ⟨i.val, by omega⟩)
                  (dir := q' ⟨i.val + 1, by omega⟩ - q' ⟨i.val, by omega⟩)
                · rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q1 q' ⟨i.val, by omega⟩).symm
                · rw [pBase_L_mid]; change 0 ≤ lineFn q' ⟨i.val, by omega⟩ (Lpt cd i); rw [lineFn_L1]; exact le_of_lt (mul_pos cd.hε_pos (cd.hsegLen_pos _))
                · rw [pBase_Q cd hq'0 hq'1, pBase_L_mid]; change 0 < lineFn q' ⟨i.val, by omega⟩ (q' ⟨i.val + 1, by omega⟩) + lineFn q' ⟨i.val, by omega⟩ (Lpt cd i)
                  rw [lineFn_q1, lineFn_L1, zero_add]; exact mul_pos cd.hε_pos (cd.hsegLen_pos _)
                · rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q1 q' ⟨i.val, by omega⟩)
                · rw [pBase_R_mid]; change lineFn q' ⟨i.val, by omega⟩ (Rpt cd i) ≤ 0; rw [lineFn_R1]; nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨i.val, by omega⟩]
              have seg_eq : ∀ {a b r s : Fin (m + 2 * k' + 0 + k')}, a ≠ b → r ≠ s →
                  ({a, b} : Finset _) = {r, s} → openSeg (pBase cd a) (pBase cd b) = openSeg (pBase cd r) (pBase cd s) :=
                fun hab hrs he => by rcases (pair_eq_pair_iff hab hrs).mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact rfl; exact openSeg_symm _ _
              rcases hL_bd with hL1 | hL2 <;> rcases hR_bd with hR1 | hR2
              · exact absurd (hL1.trans hR1.symm) hLRne
              · rw [seg_eq hLne hQL_ne hL1, seg_eq hRne hQR_ne hR2]; exact hQL_disj_QR
              · rw [seg_eq hLne hQR_ne hL2, seg_eq hRne hQL_ne hR1]; exact hQL_disj_QR.symm
              · exact absurd (hL2.trans hR2.symm) hLRne
        by_cases hj_adj1 : j₂.val = j₁.val + 1
        · have hj1_lt : j₁.val < k' := by omega
          have hj1_lt' : j₁.val + 1 < k' + 1 := Nat.succ_lt_succ hj1_lt
          have hj2_eq : j₂ = ⟨j₁.val + 1, hj1_lt'⟩ := Fin.ext hj_adj1
          subst j₂
          exact hadj_helper ⟨j₁.val, hj1_lt⟩ a₁ b₁ a₂ b₂ tag₁ tag₂ x₁ y₁ z₁ x₂ y₂ z₂ h1ne h2ne hne htri₁ htri₂ hcase₁ hcase₂
        · by_cases hj_adj2 : j₁.val = j₂.val + 1
          · have hj2_lt : j₂.val < k' := by omega
            have hj2_lt' : j₂.val + 1 < k' + 1 := Nat.succ_lt_succ hj2_lt
            have hj1_eq : j₁ = ⟨j₂.val + 1, hj2_lt'⟩ := Fin.ext hj_adj2
            subst j₁
            exact (hadj_helper ⟨j₂.val, hj2_lt⟩ a₂ b₂ a₁ b₁ tag₂ tag₁ x₂ y₂ z₂ x₁ y₁ z₁ h2ne h1ne hne.symm htri₂ htri₁ hcase₂ hcase₁).symm
          · -- Subcase C: same cell j₁ = j₂ = j!
            have hjeq : j₁ = j₂ := Fin.ext (by omega)
            subst hjeq
            -- Same tag => same triangle => openSeg_disjoint_of_tri!
            by_cases htag : tag₁ = tag₂
            · subst htag
              have hsame_tri : x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
                rcases hcase₁ with ⟨ht1, _, rfl, rfl, rfl⟩ | ⟨ht1, _, rfl, rfl, rfl⟩ | ⟨ht1, _, rfl, rfl, rfl⟩ | ⟨ht1, _, rfl, rfl, rfl⟩ <;>
                rcases hcase₂ with ⟨ht2, _, rfl, rfl, rfl⟩ | ⟨ht2, _, rfl, rfl, rfl⟩ | ⟨ht2, _, rfl, rfl, rfl⟩ | ⟨ht2, _, rfl, rfl, rfl⟩ <;>
                first | exact ⟨rfl, rfl, rfl⟩ | (rw [ht1] at ht2; exact absurd ht2 (by decide))
              obtain ⟨rfl, rfl, rfl⟩ := hsame_tri
              exact same_tri_edges_disjoint (pBase cd) hpos₁ h1ne h2ne hne htri₁ htri₂
            · -- Different tags in the same cell j₁!
              -- Helper for top vs bot (lineFn j₁), T1 vs T2 (diagTop), T3 vs T4 (diagBot)
              have hline_top : ∀ (tag : Fin 4) (x y z : Fin (m + 2 * k' + 0 + k')),
                  ((tag = 0 ∧ ∃ hj : j₁.val < k', x = cQ u v ⟨j₁.val, by omega⟩ ∧ y = cQ u v ⟨j₁.val + 1, by omega⟩ ∧ z = cL u v ⟨j₁.val + 1, by omega⟩) ∨
                   (tag = 1 ∧ ∃ hj : 1 ≤ j₁.val, x = cQ u v ⟨j₁.val, by omega⟩ ∧ y = cL u v ⟨j₁.val + 1, by omega⟩ ∧ z = cL u v ⟨j₁.val, by omega⟩)) →
                  ∀ w ∈ ({x, y, z} : Finset _), 0 ≤ lineFn q' j₁ (pBase cd w) ∧
                    (w ∉ ({cQ u v ⟨j₁.val, by omega⟩, cQ u v ⟨j₁.val + 1, by omega⟩} : Finset _) → 0 < lineFn q' j₁ (pBase cd w)) := by
                intro tag x y z hc w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hc with ⟨_, hj, rfl, rfl, rfl⟩ | ⟨_, hj, rfl, rfl, rfl⟩
                · rcases hw with rfl | rfl | rfl
                  · exact ⟨by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q0 q' j₁).symm, fun hn => absurd (by simp) hn⟩
                  · exact ⟨by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q1 q' j₁).symm, fun hn => absurd (by simp) hn⟩
                  · have hpos : 0 < lineFn q' j₁ (pBase cd (cL u v ⟨j₁.val + 1, by omega⟩)) := by
                      have hl := lineFn_L1 cd ⟨j₁.val, hj⟩
                      rw [show (⟨(⟨j₁.val, hj⟩ : Fin k').val, by omega⟩ : Fin (k' + 1)) = j₁ from Fin.ext rfl] at hl
                      rw [pBase_L_mid cd ⟨j₁.val, hj⟩, hl]; exact mul_pos cd.hε_pos (cd.hsegLen_pos _)
                    exact ⟨le_of_lt hpos, fun _ => hpos⟩
                · rcases hw with rfl | rfl | rfl
                  · exact ⟨by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q0 q' j₁).symm, fun hn => absurd (by simp) hn⟩
                  · by_cases hjk : j₁.val = k'
                    · have hfin : (⟨j₁.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨k' + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                      have heqV : cL (k' := k') u v ⟨j₁.val + 1, by omega⟩ = cQ (k' := k') u v ⟨j₁.val + 1, by omega⟩ := by
                        rw [hfin]; apply Fin.ext; rw [hcL_val, hcQ_val]; dsimp; split_ifs <;> omega
                      rw [heqV]
                      exact ⟨by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q1 q' j₁).symm, fun hn => absurd (by simp) hn⟩
                    · have hpos : 0 < lineFn q' j₁ (pBase cd (cL u v ⟨j₁.val + 1, by omega⟩)) := by
                        have hl := lineFn_L1 cd ⟨j₁.val, by omega⟩
                        rw [show (⟨(⟨j₁.val, by omega⟩ : Fin k').val, by omega⟩ : Fin (k' + 1)) = j₁ from Fin.ext rfl] at hl
                        rw [pBase_L_mid cd ⟨j₁.val, by omega⟩, hl]; exact mul_pos cd.hε_pos (cd.hsegLen_pos _)
                      exact ⟨le_of_lt hpos, fun _ => hpos⟩
                  · have hfin : (⟨j₁.val, by omega⟩ : Fin (k' + 2)) = ⟨(j₁.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                    have hpos : 0 < lineFn q' j₁ (pBase cd (cL u v ⟨j₁.val, by omega⟩)) := by
                      have hl := lineFn_L0 cd ⟨j₁.val - 1, by omega⟩
                      rw [show (⟨(⟨j₁.val - 1, by omega⟩ : Fin k').val + 1, by omega⟩ : Fin (k' + 1)) = j₁ from Fin.ext (by dsimp; omega)] at hl
                      rw [hfin, pBase_L_mid cd ⟨j₁.val - 1, by omega⟩, hl]; exact mul_pos cd.hε_pos (cd.hsegLen_pos _)
                    exact ⟨le_of_lt hpos, fun _ => hpos⟩
              have hline_bot : ∀ (tag : Fin 4) (x y z : Fin (m + 2 * k' + 0 + k')),
                  ((tag = 2 ∧ ∃ hj : j₁.val < k', x = cQ u v ⟨j₁.val + 1, by omega⟩ ∧ y = cQ u v ⟨j₁.val, by omega⟩ ∧ z = cR u v ⟨j₁.val + 1, by omega⟩) ∨
                   (tag = 3 ∧ ∃ hj : 1 ≤ j₁.val, x = cQ u v ⟨j₁.val, by omega⟩ ∧ y = cR u v ⟨j₁.val, by omega⟩ ∧ z = cR u v ⟨j₁.val + 1, by omega⟩)) →
                  ∀ w ∈ ({x, y, z} : Finset _), lineFn q' j₁ (pBase cd w) ≤ 0 ∧
                    (w ∉ ({cQ u v ⟨j₁.val, by omega⟩, cQ u v ⟨j₁.val + 1, by omega⟩} : Finset _) → lineFn q' j₁ (pBase cd w) < 0) := by
                intro tag x y z hc w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hc with ⟨_, hj, rfl, rfl, rfl⟩ | ⟨_, hj, rfl, rfl, rfl⟩
                · rcases hw with rfl | rfl | rfl
                  · exact ⟨by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q1 q' j₁), fun hn => absurd (by simp) hn⟩
                  · exact ⟨by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q0 q' j₁), fun hn => absurd (by simp) hn⟩
                  · have hneg : lineFn q' j₁ (pBase cd (cR u v ⟨j₁.val + 1, by omega⟩)) < 0 := by
                      have hl := lineFn_R1 cd ⟨j₁.val, hj⟩
                      rw [show (⟨(⟨j₁.val, hj⟩ : Fin k').val, by omega⟩ : Fin (k' + 1)) = j₁ from Fin.ext rfl] at hl
                      rw [pBase_R_mid cd ⟨j₁.val, hj⟩, hl]; nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨j₁.val, by omega⟩]
                    exact ⟨le_of_lt hneg, fun _ => hneg⟩
                · rcases hw with rfl | rfl | rfl
                  · exact ⟨by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q0 q' j₁), fun hn => absurd (by simp) hn⟩
                  · have hfin : (⟨j₁.val, by omega⟩ : Fin (k' + 2)) = ⟨(j₁.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                    have hneg : lineFn q' j₁ (pBase cd (cR u v ⟨j₁.val, by omega⟩)) < 0 := by
                      have hl := lineFn_R0 cd ⟨j₁.val - 1, by omega⟩
                      rw [show (⟨(⟨j₁.val - 1, by omega⟩ : Fin k').val + 1, by omega⟩ : Fin (k' + 1)) = j₁ from Fin.ext (by dsimp; omega)] at hl
                      rw [hfin, pBase_R_mid cd ⟨j₁.val - 1, by omega⟩, hl]; nlinarith [cd.hε_pos, cd.hsegLen_pos j₁]
                    exact ⟨le_of_lt hneg, fun _ => hneg⟩
                  · by_cases hjk : j₁.val = k'
                    · have hfin : (⟨j₁.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨k' + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                      have heqV : cR (k' := k') u v ⟨j₁.val + 1, by omega⟩ = cQ (k' := k') u v ⟨j₁.val + 1, by omega⟩ := by
                        rw [hfin]; apply Fin.ext; rw [hcR_val, hcQ_val]; dsimp; split_ifs <;> omega
                      rw [heqV]
                      exact ⟨by rw [pBase_Q cd hq'0 hq'1]; exact le_of_eq (lineFn_q1 q' j₁), fun hn => absurd (by simp) hn⟩
                    · have hneg : lineFn q' j₁ (pBase cd (cR u v ⟨j₁.val + 1, by omega⟩)) < 0 := by
                        have hl := lineFn_R1 cd ⟨j₁.val, by omega⟩
                        rw [show (⟨(⟨j₁.val, by omega⟩ : Fin k').val, by omega⟩ : Fin (k' + 1)) = j₁ from Fin.ext rfl] at hl
                        rw [pBase_R_mid cd ⟨j₁.val, by omega⟩, hl]; nlinarith [cd.hε_pos, cd.hsegLen_pos ⟨j₁.val, by omega⟩]
                      exact ⟨le_of_lt hneg, fun _ => hneg⟩
              obtain ⟨ha₁, hb₁⟩ := edge_in_tri_endpoints htri₁
              obtain ⟨ha₂, hb₂⟩ := edge_in_tri_endpoints htri₂
              have htop_vs_bot : ∀ {tT tB : Fin 4} {xT yT zT xB yB zB aT bT aB bB : Fin (m + 2 * k' + 0 + k')},
                  aT ≠ bT → aB ≠ bB → ({aT, bT} : Finset _) ≠ {aB, bB} →
                  aT ∈ ({xT, yT, zT} : Finset _) → bT ∈ ({xT, yT, zT} : Finset _) →
                  aB ∈ ({xB, yB, zB} : Finset _) → bB ∈ ({xB, yB, zB} : Finset _) →
                  ((tT = 0 ∧ ∃ hj : j₁.val < k', xT = cQ u v ⟨j₁.val, by omega⟩ ∧ yT = cQ u v ⟨j₁.val + 1, by omega⟩ ∧ zT = cL u v ⟨j₁.val + 1, by omega⟩) ∨
                   (tT = 1 ∧ ∃ hj : 1 ≤ j₁.val, xT = cQ u v ⟨j₁.val, by omega⟩ ∧ yT = cL u v ⟨j₁.val + 1, by omega⟩ ∧ zT = cL u v ⟨j₁.val, by omega⟩)) →
                  ((tB = 2 ∧ ∃ hj : j₁.val < k', xB = cQ u v ⟨j₁.val + 1, by omega⟩ ∧ yB = cQ u v ⟨j₁.val, by omega⟩ ∧ zB = cR u v ⟨j₁.val + 1, by omega⟩) ∨
                   (tB = 3 ∧ ∃ hj : 1 ≤ j₁.val, xB = cQ u v ⟨j₁.val, by omega⟩ ∧ yB = cR u v ⟨j₁.val, by omega⟩ ∧ zB = cR u v ⟨j₁.val + 1, by omega⟩)) →
                  Disjoint (openSeg (pBase cd aT) (pBase cd bT)) (openSeg (pBase cd aB) (pBase cd bB)) := by
                intro tT tB xT yT zT xB yB zB aT bT aB bB hTne hBne hTBne haT hbT haB hbB hcT hcB
                exact disjoint_openSeg_of_shared_line (base := q' ⟨j₁.val, by omega⟩)
                  (dir := q' ⟨j₁.val + 1, by omega⟩ - q' ⟨j₁.val, by omega⟩)
                  (s₁ := cQ u v ⟨j₁.val, by omega⟩) (s₂ := cQ u v ⟨j₁.val + 1, by omega⟩)
                  hTBne hTne hBne (hline_top tT xT yT zT hcT aT haT).1 (hline_top tT xT yT zT hcT bT hbT).1
                  (hline_bot tB xB yB zB hcB aB haB).1 (hline_bot tB xB yB zB hcB bB hbB).1
                  (fun h => by change 0 < lineFn q' j₁ (pBase cd aT) + lineFn q' j₁ (pBase cd bT); rcases h with ha | hb
                               · linarith [(hline_top tT xT yT zT hcT aT haT).2 ha, (hline_top tT xT yT zT hcT bT hbT).1]
                               · linarith [(hline_top tT xT yT zT hcT bT hbT).2 hb, (hline_top tT xT yT zT hcT aT haT).1])
                  (fun h => by change lineFn q' j₁ (pBase cd aB) + lineFn q' j₁ (pBase cd bB) < 0; rcases h with ha | hb
                               · linarith [(hline_bot tB xB yB zB hcB aB haB).2 ha, (hline_bot tB xB yB zB hcB bB hbB).1]
                               · linarith [(hline_bot tB xB yB zB hcB bB hbB).2 hb, (hline_bot tB xB yB zB hcB aB haB).1])
              have hT2_vs_T1 : ∀ {aT2 bT2 aT1 bT1 : Fin (m + 2 * k' + 0 + k')},
                  aT2 ≠ bT2 → aT1 ≠ bT1 → ({aT2, bT2} : Finset _) ≠ {aT1, bT1} →
                  (1 ≤ j₁.val) → (j₁.val < k') →
                  aT2 ∈ ({cQ u v ⟨j₁.val, by omega⟩, cL u v ⟨j₁.val + 1, by omega⟩, cL u v ⟨j₁.val, by omega⟩} : Finset _) →
                  bT2 ∈ ({cQ u v ⟨j₁.val, by omega⟩, cL u v ⟨j₁.val + 1, by omega⟩, cL u v ⟨j₁.val, by omega⟩} : Finset _) →
                  aT1 ∈ ({cQ u v ⟨j₁.val, by omega⟩, cQ u v ⟨j₁.val + 1, by omega⟩, cL u v ⟨j₁.val + 1, by omega⟩} : Finset _) →
                  bT1 ∈ ({cQ u v ⟨j₁.val, by omega⟩, cQ u v ⟨j₁.val + 1, by omega⟩, cL u v ⟨j₁.val + 1, by omega⟩} : Finset _) →
                  Disjoint (openSeg (pBase cd aT2) (pBase cd bT2)) (openSeg (pBase cd aT1) (pBase cd bT1)) := by
                intro aT2 bT2 aT1 bT1 h2ne' h1ne' h21ne hjlo hjhi ha2 hb2 ha1 hb1
                have hpT2 : 0 < cross (pBase cd (cQ u v ⟨j₁.val, by omega⟩))
                    (pBase cd (cL u v ⟨j₁.val + 1, by omega⟩)) (pBase cd (cL u v ⟨j₁.val, by omega⟩)) := by
                  have h1' : (⟨j₁.val, by omega⟩ : Fin (k' + 2)) = ⟨(j₁.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  have h2' : (⟨j₁.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨(j₁.val - 1) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [h1', h2']; exact (corridor_tris_pos cd hq'0 hq'1 ⟨j₁.val - 1, by omega⟩).2.1
                have hpT1 : cross (pBase cd (cQ u v ⟨j₁.val, by omega⟩))
                    (pBase cd (cL u v ⟨j₁.val + 1, by omega⟩)) (pBase cd (cQ u v ⟨j₁.val + 1, by omega⟩)) < 0 := by
                  rw [cross_swap23]; linarith [(corridor_tris_pos cd hq'0 hq'1 ⟨j₁.val, hjhi⟩).1]
                let base := pBase cd (cQ u v ⟨j₁.val, by omega⟩)
                let dir := pBase cd (cL u v ⟨j₁.val + 1, by omega⟩) - base
                have hA : ∀ w ∈ ({cQ u v ⟨j₁.val, by omega⟩, cL u v ⟨j₁.val + 1, by omega⟩, cL u v ⟨j₁.val, by omega⟩} : Finset _),
                    0 ≤ affCross base dir (pBase cd w) ∧
                    (w ∉ ({cQ u v ⟨j₁.val, by omega⟩, cL u v ⟨j₁.val + 1, by omega⟩} : Finset _) → 0 < affCross base dir (pBase cd w)) := by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl
                  · exact ⟨by unfold affCross; simp [base, cross_zero_right], fun hn => absurd (by simp) hn⟩
                  · exact ⟨by unfold affCross; dsimp only [base, dir]; exact le_of_eq (cross_zero_self _).symm, fun hn => absurd (by simp) hn⟩
                  · exact ⟨by unfold affCross; rw [← cross_eq_zero_sub]; exact le_of_lt hpT2,
                      fun _ => by unfold affCross; rw [← cross_eq_zero_sub]; exact hpT2⟩
                have hB : ∀ w ∈ ({cQ u v ⟨j₁.val, by omega⟩, cQ u v ⟨j₁.val + 1, by omega⟩, cL u v ⟨j₁.val + 1, by omega⟩} : Finset _),
                    affCross base dir (pBase cd w) ≤ 0 ∧
                    (w ∉ ({cQ u v ⟨j₁.val, by omega⟩, cL u v ⟨j₁.val + 1, by omega⟩} : Finset _) → affCross base dir (pBase cd w) < 0) := by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl
                  · exact ⟨by unfold affCross; simp [base, cross_zero_right], fun hn => absurd (by simp) hn⟩
                  · exact ⟨by unfold affCross; rw [← cross_eq_zero_sub]; exact le_of_lt hpT1,
                      fun _ => by unfold affCross; rw [← cross_eq_zero_sub]; exact hpT1⟩
                  · exact ⟨by unfold affCross; dsimp only [base, dir]; exact le_of_eq (cross_zero_self _), fun hn => absurd (by simp) hn⟩
                exact disjoint_openSeg_of_shared_line (base := base) (dir := dir)
                  (s₁ := cQ u v ⟨j₁.val, by omega⟩) (s₂ := cL u v ⟨j₁.val + 1, by omega⟩)
                  h21ne h2ne' h1ne' (hA aT2 ha2).1 (hA bT2 hb2).1 (hB aT1 ha1).1 (hB bT1 hb1).1
                  (fun h => by rcases h with ha | hb; linarith [(hA aT2 ha2).2 ha, (hA bT2 hb2).1]; linarith [(hA bT2 hb2).2 hb, (hA aT2 ha2).1])
                  (fun h => by rcases h with ha | hb; linarith [(hB aT1 ha1).2 ha, (hB bT1 hb1).1]; linarith [(hB bT1 hb1).2 hb, (hB aT1 ha1).1])
              have hT3_vs_T4 : ∀ {aT3 bT3 aT4 bT4 : Fin (m + 2 * k' + 0 + k')},
                  aT3 ≠ bT3 → aT4 ≠ bT4 → ({aT3, bT3} : Finset _) ≠ {aT4, bT4} →
                  (1 ≤ j₁.val) → (j₁.val < k') →
                  aT3 ∈ ({cQ u v ⟨j₁.val + 1, by omega⟩, cQ u v ⟨j₁.val, by omega⟩, cR u v ⟨j₁.val + 1, by omega⟩} : Finset _) →
                  bT3 ∈ ({cQ u v ⟨j₁.val + 1, by omega⟩, cQ u v ⟨j₁.val, by omega⟩, cR u v ⟨j₁.val + 1, by omega⟩} : Finset _) →
                  aT4 ∈ ({cQ u v ⟨j₁.val, by omega⟩, cR u v ⟨j₁.val, by omega⟩, cR u v ⟨j₁.val + 1, by omega⟩} : Finset _) →
                  bT4 ∈ ({cQ u v ⟨j₁.val, by omega⟩, cR u v ⟨j₁.val, by omega⟩, cR u v ⟨j₁.val + 1, by omega⟩} : Finset _) →
                  Disjoint (openSeg (pBase cd aT3) (pBase cd bT3)) (openSeg (pBase cd aT4) (pBase cd bT4)) := by
                intro aT3 bT3 aT4 bT4 h3ne' h4ne' h34ne hjlo hjhi ha3 hb3 ha4 hb4
                have hpT3 : 0 < cross (pBase cd (cQ u v ⟨j₁.val, by omega⟩))
                    (pBase cd (cR u v ⟨j₁.val + 1, by omega⟩)) (pBase cd (cQ u v ⟨j₁.val + 1, by omega⟩)) := by
                  rw [cross_cyclic, cross_cyclic]; exact (corridor_tris_pos cd hq'0 hq'1 ⟨j₁.val, hjhi⟩).2.2.1
                have hpT4 : cross (pBase cd (cQ u v ⟨j₁.val, by omega⟩))
                    (pBase cd (cR u v ⟨j₁.val + 1, by omega⟩)) (pBase cd (cR u v ⟨j₁.val, by omega⟩)) < 0 := by
                  rw [cross_swap23]
                  have h1' : (⟨j₁.val, by omega⟩ : Fin (k' + 2)) = ⟨(j₁.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  have h2' : (⟨j₁.val + 1, by omega⟩ : Fin (k' + 2)) = ⟨(j₁.val - 1) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [h1', h2']; linarith [(corridor_tris_pos cd hq'0 hq'1 ⟨j₁.val - 1, by omega⟩).2.2.2]
                let base := pBase cd (cQ u v ⟨j₁.val, by omega⟩)
                let dir := pBase cd (cR u v ⟨j₁.val + 1, by omega⟩) - base
                have hA : ∀ w ∈ ({cQ u v ⟨j₁.val + 1, by omega⟩, cQ u v ⟨j₁.val, by omega⟩, cR u v ⟨j₁.val + 1, by omega⟩} : Finset _),
                    0 ≤ affCross base dir (pBase cd w) ∧
                    (w ∉ ({cQ u v ⟨j₁.val, by omega⟩, cR u v ⟨j₁.val + 1, by omega⟩} : Finset _) → 0 < affCross base dir (pBase cd w)) := by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl
                  · exact ⟨by unfold affCross; rw [← cross_eq_zero_sub]; exact le_of_lt hpT3,
                      fun _ => by unfold affCross; rw [← cross_eq_zero_sub]; exact hpT3⟩
                  · exact ⟨by unfold affCross; simp [base, cross_zero_right], fun hn => absurd (by simp) hn⟩
                  · exact ⟨by unfold affCross; dsimp only [base, dir]; exact le_of_eq (cross_zero_self _).symm, fun hn => absurd (by simp) hn⟩
                have hB : ∀ w ∈ ({cQ u v ⟨j₁.val, by omega⟩, cR u v ⟨j₁.val, by omega⟩, cR u v ⟨j₁.val + 1, by omega⟩} : Finset _),
                    affCross base dir (pBase cd w) ≤ 0 ∧
                    (w ∉ ({cQ u v ⟨j₁.val, by omega⟩, cR u v ⟨j₁.val + 1, by omega⟩} : Finset _) → affCross base dir (pBase cd w) < 0) := by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl
                  · exact ⟨by unfold affCross; simp [base, cross_zero_right], fun hn => absurd (by simp) hn⟩
                  · exact ⟨by unfold affCross; rw [← cross_eq_zero_sub]; exact le_of_lt hpT4,
                      fun _ => by unfold affCross; rw [← cross_eq_zero_sub]; exact hpT4⟩
                  · exact ⟨by unfold affCross; dsimp only [base, dir]; exact le_of_eq (cross_zero_self _), fun hn => absurd (by simp) hn⟩
                exact disjoint_openSeg_of_shared_line (base := base) (dir := dir)
                  (s₁ := cQ u v ⟨j₁.val, by omega⟩) (s₂ := cR u v ⟨j₁.val + 1, by omega⟩)
                  h34ne h3ne' h4ne' (hA aT3 ha3).1 (hA bT3 hb3).1 (hB aT4 ha4).1 (hB bT4 hb4).1
                  (fun h => by rcases h with ha | hb; linarith [(hA aT3 ha3).2 ha, (hA bT3 hb3).1]; linarith [(hA bT3 hb3).2 hb, (hA aT3 ha3).1])
                  (fun h => by rcases h with ha | hb; linarith [(hB aT4 ha4).2 ha, (hB bT4 hb4).1]; linarith [(hB bT4 hb4).2 hb, (hB aT4 ha4).1])
              rcases hcase₁ with ⟨ht1, hj1, rfl, rfl, rfl⟩ | ⟨ht1, hj1, rfl, rfl, rfl⟩ | ⟨ht1, hj1, rfl, rfl, rfl⟩ | ⟨ht1, hj1, rfl, rfl, rfl⟩ <;>
              rcases hcase₂ with ⟨ht2, hj2, rfl, rfl, rfl⟩ | ⟨ht2, hj2, rfl, rfl, rfl⟩ | ⟨ht2, hj2, rfl, rfl, rfl⟩ | ⟨ht2, hj2, rfl, rfl, rfl⟩
              · exact absurd (ht1.trans ht2.symm) htag
              · exact (hT2_vs_T1 h2ne h1ne hne.symm hj2 hj1 ha₂ hb₂ ha₁ hb₁).symm
              · exact htop_vs_bot h1ne h2ne hne ha₁ hb₁ ha₂ hb₂ (Or.inl ⟨ht1, hj1, rfl, rfl, rfl⟩) (Or.inl ⟨ht2, hj2, rfl, rfl, rfl⟩)
              · exact htop_vs_bot h1ne h2ne hne ha₁ hb₁ ha₂ hb₂ (Or.inl ⟨ht1, hj1, rfl, rfl, rfl⟩) (Or.inr ⟨ht2, hj2, rfl, rfl, rfl⟩)
              · exact hT2_vs_T1 h1ne h2ne hne hj1 hj2 ha₁ hb₁ ha₂ hb₂
              · exact absurd (ht1.trans ht2.symm) htag
              · exact htop_vs_bot h1ne h2ne hne ha₁ hb₁ ha₂ hb₂ (Or.inr ⟨ht1, hj1, rfl, rfl, rfl⟩) (Or.inl ⟨ht2, hj2, rfl, rfl, rfl⟩)
              · exact htop_vs_bot h1ne h2ne hne ha₁ hb₁ ha₂ hb₂ (Or.inr ⟨ht1, hj1, rfl, rfl, rfl⟩) (Or.inr ⟨ht2, hj2, rfl, rfl, rfl⟩)
              · exact (htop_vs_bot h2ne h1ne hne.symm ha₂ hb₂ ha₁ hb₁ (Or.inl ⟨ht2, hj2, rfl, rfl, rfl⟩) (Or.inl ⟨ht1, hj1, rfl, rfl, rfl⟩)).symm
              · exact (htop_vs_bot h2ne h1ne hne.symm ha₂ hb₂ ha₁ hb₁ (Or.inr ⟨ht2, hj2, rfl, rfl, rfl⟩) (Or.inl ⟨ht1, hj1, rfl, rfl, rfl⟩)).symm
              · exact absurd (ht1.trans ht2.symm) htag
              · exact hT3_vs_T4 h1ne h2ne hne hj2 hj1 ha₁ hb₁ ha₂ hb₂
              · exact (htop_vs_bot h2ne h1ne hne.symm ha₂ hb₂ ha₁ hb₁ (Or.inl ⟨ht2, hj2, rfl, rfl, rfl⟩) (Or.inr ⟨ht1, hj1, rfl, rfl, rfl⟩)).symm
              · exact (htop_vs_bot h2ne h1ne hne.symm ha₂ hb₂ ha₁ hb₁ (Or.inr ⟨ht2, hj2, rfl, rfl, rfl⟩) (Or.inr ⟨ht1, hj1, rfl, rfl, rfl⟩)).symm
              · exact (hT3_vs_T4 h2ne h1ne hne.symm hj1 hj2 ha₂ hb₂ ha₁ hb₁).symm
              · exact absurd (ht1.trans ht2.symm) htag
  refine ⟨⟨hcard_EBase, ?_, ?_⟩, huv_not⟩
  · -- No vertex w ≠ a, b lies on openSeg (pBase a) (pBase b)
    intro a b hab w hwa hwb hmem
    rcases Finset.mem_union.mp hab with hG | hC
    · obtain ⟨a', b', hadj, rfl, rfl⟩ := (hmem_EG a b).mp hG
      rw [pBase_G, pBase_G] at hmem
      rcases classify_base_vert u v w with ⟨w', rfl⟩ | ⟨i, hwi⟩
      · rw [pBase_G] at hmem
        exact hG_no_vert a' b' hadj w' (fun h => hwa (Fin.ext (by have := congrArg Fin.val h; exact this)))
          (fun h => hwb (Fin.ext (by have := congrArg Fin.val h; exact this))) hmem
      · -- w is a bend vertex at i : Fin k', within M*ε of BOTH S i and S (i+1)
        have hdw := bend_vert_dist_S cd hq'0 hq'1 i hwi
        by_cases h0 : (a' = u ∨ b' = u) ∧ i.val = 0
        · -- Use S (i+1) = S 1: cannot touch u at j=1 (since 1 ≠ 0) and cannot touch v (since ¬ G.Adj u v)
          have hnv : ¬ ((a' = v ∨ b' = v) ∧ i.val + 1 = k') := by
            rintro ⟨hv1, _⟩
            rcases h0.1 with rfl | rfl <;> rcases hv1 with rfl | rfl
            · exact huv rfl
            · exact hnuv hadj
            · exact hnuv hadj.symm
            · exact huv rfl
          have hgt := cd.hdist_edge a' b' ⟨i.val + 1, by omega⟩ hadj (fun h => by dsimp at h; omega) hnv
            (pBase cd w) (openSeg_subset_closedSeg _ _ hmem) (q' ⟨i.val + 1, by omega⟩) (left_mem_closedSeg _ _)
          linarith
        · have hgt := cd.hdist_edge a' b' ⟨i.val, by omega⟩ hadj h0 (fun h => by dsimp at h; omega)
            (pBase cd w) (openSeg_subset_closedSeg _ _ hmem) (q' ⟨i.val + 1, by omega⟩) (right_mem_closedSeg _ _)
          linarith
    · obtain ⟨j, tag, x, y, z, htri, hcase⟩ := mem_E_corr_unpack hC
      have hemp := (htri_props j tag x y z hcase).1
      have hpos := hemp.2.2.2.1
      have hne_tri : x ≠ y ∧ y ≠ z ∧ z ≠ x :=
        ⟨fun h => by subst h; unfold cross at hpos; linarith,
         fun h => by subst h; unfold cross at hpos; linarith,
         fun h => by subst h; unfold cross at hpos; linarith⟩
      by_cases hwin : w ∈ ({x, y, z} : Finset _)
      · -- w is the 3rd vertex of triangle (x, y, z): cross(p a, p b, p w) ≠ 0
        have hcr_ne : cross (pBase cd a) (pBase cd b) (pBase cd w) ≠ 0 := by
          obtain ⟨ha_in, hb_in⟩ := edge_in_tri_endpoints htri
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in hwin
          have hab_ne := hpair_ne a b hab
          rcases ha_in with rfl | rfl | rfl <;> rcases hb_in with rfl | rfl | rfl <;>
            rcases hwin with rfl | rfl | rfl <;>
            first | exact absurd rfl hab_ne | exact absurd rfl hwa | exact absurd rfl hwb |
              (rw [cross_cyclic] at *; linarith) | (rw [cross_swap23] at *; linarith) |
              (rw [cross_cyclic, cross_swap23] at *; linarith) | (rw [cross_swap23, cross_cyclic] at *; linarith) |
              linarith
        exact not_mem_openSeg_of_affCross_zero (base := pBase cd a) (dir := pBase cd b - pBase cd a)
          (by unfold affCross; simp [cross_zero_right])
          (by unfold affCross; exact cross_zero_self _)
          (by unfold affCross; rw [← cross_eq_zero_sub]; exact hcr_ne) hmem
      · exact hemp.2.2.2.2 w hwin
          (openSeg_subset_triClosed_of_triEdges (pBase cd) (hpair_ne a b hab) hne_tri.1 hne_tri.2.1 hne_tri.2.2 htri hmem)
  · -- Pairwise disjointness of openSeg for distinct edges in EBase
    intro a₁ b₁ a₂ b₂ h1 h2 hne
    rcases Finset.mem_union.mp h1 with hG1 | hC1 <;> rcases Finset.mem_union.mp h2 with hG2 | hC2
    · obtain ⟨a₁', b₁', hadj1, rfl, rfl⟩ := (hmem_EG a₁ b₁).mp hG1
      obtain ⟨a₂', b₂', hadj2, rfl, rfl⟩ := (hmem_EG a₂ b₂).mp hG2
      rw [pBase_G, pBase_G, pBase_G, pBase_G]
      refine hG_disj a₁' b₁' a₂' b₂' hadj1 hadj2 fun heq => hne ?_
      have := congrArg (Finset.image (fun w : Fin m => (⟨w.val, by omega⟩ : Fin (m + 2 * k' + 0 + k')))) heq
      simpa using this
    · obtain ⟨a₁', b₁', hadj1, rfl, rfl⟩ := (hmem_EG a₁ b₁).mp hG1
      obtain ⟨j, tag, x, y, z, htri, hcase⟩ := mem_E_corr_unpack hC2
      have hpos := (htri_props j tag x y z hcase).1.2.2.2.1
      have hne_tri : x ≠ y ∧ y ≠ z ∧ z ≠ x :=
        ⟨fun h => by subst h; unfold cross at hpos; linarith,
         fun h => by subst h; unfold cross at hpos; linarith,
         fun h => by subst h; unfold cross at hpos; linarith⟩
      rw [pBase_G, pBase_G]
      exact (hG_disj_corr a₁' b₁' j tag x y z hadj1 hcase).mono_right
        (openSeg_subset_triClosed_of_triEdges (pBase cd) (hpair_ne a₂ b₂ h2) hne_tri.1 hne_tri.2.1 hne_tri.2.2 htri)
    · obtain ⟨a₂', b₂', hadj2, rfl, rfl⟩ := (hmem_EG a₂ b₂).mp hG2
      obtain ⟨j, tag, x, y, z, htri, hcase⟩ := mem_E_corr_unpack hC1
      have hpos := (htri_props j tag x y z hcase).1.2.2.2.1
      have hne_tri : x ≠ y ∧ y ≠ z ∧ z ≠ x :=
        ⟨fun h => by subst h; unfold cross at hpos; linarith,
         fun h => by subst h; unfold cross at hpos; linarith,
         fun h => by subst h; unfold cross at hpos; linarith⟩
      rw [pBase_G, pBase_G]
      exact ((hG_disj_corr a₂' b₂' j tag x y z hadj2 hcase).mono_right
        (openSeg_subset_triClosed_of_triEdges (pBase cd) (hpair_ne a₁ b₁ h1) hne_tri.1 hne_tri.2.1 hne_tri.2.2 htri)).symm
    · exact hcorr_disj_corr a₁ b₁ a₂ b₂ hC1 hC2 hne

/-! Section 6: Final Assembly of `H2` -/

theorem solve_H2 :
    ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (p : Fin m → E2) (u v : Fin m)
      (k : ℕ) (q : Fin (k + 2) → E2),
      Function.Injective (affineGraphMap (G := G) p) →
      u ≠ v → ¬ G.Adj u v →
      q 0 = p u → q (Fin.last (k + 1)) = p v →
      Function.Injective (polyline q) →
      (∀ t : Set.Icc (0 : ℝ) 1, 0 < t.1 → t.1 < 1 →
        polyline q t ∉ Set.range (affineGraphMap (G := G) p)) →
      ∃ (k' : ℕ) (_ : 1 ≤ k') (q' : Fin (k' + 2) → E2) (extra : ℕ)
        (p₀ : Fin (m + 2 * k' + extra + k') → E2)
        (E₀ : Finset (Finset (Fin (m + 2 * k' + extra + k')))),
        (∀ t : Set.Icc (0 : ℝ) 1, polyline q' t = polyline q t) ∧
        (∀ w : Fin m, p₀ ⟨w.val, by omega⟩ = p w) ∧
        (∀ i : Fin (k' + 2), p₀ (polyVert (extra := extra) u v i) = q' i) ∧
        Function.Injective p₀ ∧
        IsGoodEdgeSet p₀ E₀ ∧
        (∀ a b : Fin m, G.Adj a b → ({⟨a.val, by omega⟩, ⟨b.val, by omega⟩} : Finset _) ∈ E₀) ∧
        (∀ i : Fin k',
          let Qi := polyVert (extra := extra) u v ⟨i.val, by omega⟩
          let Qi1 := polyVert (extra := extra) u v ⟨i.val + 1, by omega⟩
          let Li1 := topBdry (extra := extra) u v ⟨i.val + 1, by omega⟩
          let Li2 := topBdry (extra := extra) u v ⟨i.val + 2, by omega⟩
          let Ri1 := botBdry (extra := extra) u v ⟨i.val + 1, by omega⟩
          let Ri2 := botBdry (extra := extra) u v ⟨i.val + 2, by omega⟩
          IsEmptyTri p₀ E₀ Qi Qi1 Li1 ∧ IsEmptyTri p₀ E₀ Qi1 Li2 Li1 ∧
          IsEmptyTri p₀ E₀ Qi1 Qi Ri1 ∧ IsEmptyTri p₀ E₀ Qi1 Ri1 Ri2) ∧
        ((∃ w : Fin (m + 2 * k' + extra + k'),
            w ≠ ⟨u.val, by omega⟩ ∧ w ≠ ⟨v.val, by omega⟩ ∧ p₀ w ∈ openSeg (p u) (p v)) ∨
          (∃ a b : Fin (m + 2 * k' + extra + k'),
            ({a, b} : Finset _) ∈ E₀ ∧ ({a, b} : Finset _) ≠ {⟨u.val, by omega⟩, ⟨v.val, by omega⟩} ∧
            ¬ Disjoint (openSeg (p u) (p v)) (openSeg (p₀ a) (p₀ b)))) := by
  intro m G p u v k q hp_inj huv hnuv hq0 hq1 hq_inj hclear
  obtain ⟨hp_vert_inj, _, _⟩ := graph_edges_good hp_inj
  obtain ⟨k', hk', q', hq'0_eq, hq'1_eq, hq'_eq⟩ := refine_polyline q
  have hq'0 : q' 0 = p u := hq'0_eq.trans hq0
  have hq'1 : q' (Fin.last (k' + 1)) = p v := hq'1_eq.trans hq1
  have hq'_inj : Function.Injective (polyline q') := fun t₁ t₂ h =>
    hq_inj (by rw [← hq'_eq t₁, ← hq'_eq t₂, h])
  have hclear' : ∀ t : Set.Icc (0 : ℝ) 1, 0 < t.1 → t.1 < 1 →
      polyline q' t ∉ Set.range (affineGraphMap (G := G) p) := fun t h0 h1 => by
    rw [hq'_eq t]; exact hclear t h0 h1
  obtain ⟨cd⟩ := exists_corridorData hk' hp_inj q' hq'0 hq'1 hq'_inj hclear'
  have hpBase_inj := pBase_injective cd hp_vert_inj hq'0 hq'1
  obtain ⟨hEBase_good, huv_not⟩ := EBase_isGood hk' huv hnuv hp_inj cd hq'0 hq'1
  have hEBase_G : ∀ a b : Fin m, G.Adj a b → ({⟨a.val, by omega⟩, ⟨b.val, by omega⟩} : Finset _) ∈ EBase (k' := k') G u v :=
    fun a b hab => Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩)
  obtain ⟨extra, p₀, E₀, hp₀_G, hp₀_Q, hp₀_inj, hE₀_good, hE₀_G, hcorr, hblock⟩ :=
    lift_extra_zero_to_one hk' huv hnuv (fun h => huv (hp_vert_inj h))
      (pBase cd) (EBase G u v) (pBase_G cd) (pBase_Q cd hq'0 hq'1) hpBase_inj hEBase_good
      hEBase_G huv_not (corridor_tris_empty cd hq'0 hq'1)
  exact ⟨k', hk', q', extra, p₀, E₀, hq'_eq, hp₀_G, hp₀_Q, hp₀_inj, hE₀_good, hE₀_G, hcorr, hblock⟩

end OMA.H2_Full

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H2 :=
  OMA.H2_Full.solve_H2
