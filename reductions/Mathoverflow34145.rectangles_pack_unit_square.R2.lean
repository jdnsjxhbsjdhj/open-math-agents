import FormalConjectures.Mathoverflow.«34145»

/-
# Epsilon-Slack Reduction via 0/90-Degree Orientation Bridge and Dyadic Shelf Tail Packing

Reduces `Mathoverflow34145.rectangles_pack_unit_square` to two independent mathematical pillars:

- `H1`: Purely algebraic finite prefix packing with positive slack and 90-degree rotations:
  for every `k ≥ 1`, the first `k` rectangles `{0, ..., k - 1}` pack with `0`-degree or `90`-degree
  orientations inside `[0, 1 + 1 / k] × [0, 1 + 1 / k]`.
- `H2`: Greg Martin's epsilon-slack compactness limit: if for every `ε > 0` the full sequence of
  rectangles packs into `[0, 1 + ε] × [0, 1 + ε]`, then it packs into `unitSquare`.

Unconditionally proved inside this reduction:
1. Exact `toSet` characterizations for axis-parallel rectangles at both rotation `0` and
   rotation `π / 2`, eliminating `rigidMotion`, `Angle`, `scale`, and `interior` while retaining
   90-degree rotations.
2. Exact closed-form dyadic shelf packing of the infinite tail `{n | k ≤ n}` inside the strip
   `[0, 1] × [1 + 1 / k, 1 + 3 / k]` for every `k ≥ 1`.
3. Gluing of any finite `0/90`-degree prefix packing in `[0, 1 + 1 / k]²` with the dyadic shelf
   tail into a full `Configuration` packing inside `[0, 1 + 3 / k]² ⊆ [0, 1 + ε]²`.
-/

namespace OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2

open Mathoverflow34145

/-- For every `k ≥ 1`, the first `k` rectangles `0 ≤ n < k` admit a coordinate packing with
0-degree or 90-degree orientations inside `[0, 1 + 1 / k] × [0, 1 + 1 / k]`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ (x y : ℕ → ℝ) (r : ℕ → Bool),
      (∀ n : ℕ, n < k →
        0 ≤ x n ∧ x n + (if r n then 1 / ((n : ℝ) + 2) else 1 / ((n : ℝ) + 1)) ≤ 1 + 1 / (k : ℝ) ∧
        0 ≤ y n ∧ y n + (if r n then 1 / ((n : ℝ) + 1) else 1 / ((n : ℝ) + 2)) ≤ 1 + 1 / (k : ℝ)) ∧
      (∀ m n : ℕ, m < k → n < k → m ≠ n →
        x m + (if r m then 1 / ((m : ℝ) + 2) else 1 / ((m : ℝ) + 1)) ≤ x n ∨
        x n + (if r n then 1 / ((n : ℝ) + 2) else 1 / ((n : ℝ) + 1)) ≤ x m ∨
        y m + (if r m then 1 / ((m : ℝ) + 1) else 1 / ((m : ℝ) + 2)) ≤ y n ∨
        y n + (if r n then 1 / ((n : ℝ) + 1) else 1 / ((n : ℝ) + 2)) ≤ y m)

/-- Greg Martin's epsilon-slack compactness limit: if for every `ε > 0` the full sequence of
rectangles packs inside `[0, 1 + ε] × [0, 1 + ε]`, then it packs inside `unitSquare`. -/
def H2 : Prop :=
  (∀ ε : ℝ, 0 < ε →
    ∃ c : Configuration,
      (∀ n : ℕ, (c.rect n).toSet ⊆ { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 + ε ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 + ε }) ∧
      c.IsPacking) →
  ∃ c : Configuration, (∀ n : ℕ, (c.rect n).toSet ⊆ unitSquare) ∧ c.IsPacking

lemma rect_toSet_zero (w h x y : ℝ) (hw : 0 < w) (hh : 0 < h) :
    (Rectangle.mk w h (x, y) 0).toSet = Set.Icc x (x + w) ×ˢ Set.Icc y (y + h) := by
  ext p
  simp only [Rectangle.toSet, Set.mem_image, rigidMotion, scale, unitSquare,
    Real.Angle.cos_zero, Real.Angle.sin_zero, mul_one, mul_zero, sub_zero, add_zero,
    Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, ⟨u, ⟨hu0, hu1, hv0, hv1⟩, rfl⟩, rfl⟩
    constructor <;> constructor <;> nlinarith
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    refine ⟨(p.1 - x, p.2 - y), ⟨((p.1 - x) / w, (p.2 - y) / h), ?_, ?_⟩, ?_⟩
    · refine ⟨div_nonneg (by linarith) hw.le, (div_le_one hw).mpr (by linarith),
        div_nonneg (by linarith) hh.le, (div_le_one hh).mpr (by linarith)⟩
    · ext
      · exact mul_div_cancel₀ (p.1 - x) hw.ne'
      · exact mul_div_cancel₀ (p.2 - y) hh.ne'
    · ext <;> dsimp <;> ring

lemma rect_toSet_pi_div_two (w h x y : ℝ) (hw : 0 < w) (hh : 0 < h) :
    (Rectangle.mk w h (x + h, y) (Real.pi / 2 : ℝ)).toSet =
      Set.Icc x (x + h) ×ˢ Set.Icc y (y + w) := by
  ext p
  simp only [Rectangle.toSet, Set.mem_image, rigidMotion, scale, unitSquare,
    Real.Angle.cos_coe, Real.Angle.sin_coe, Real.cos_pi_div_two, Real.sin_pi_div_two,
    mul_one, mul_zero, add_zero, Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, ⟨u, ⟨hu0, hu1, hv0, hv1⟩, rfl⟩, rfl⟩
    constructor <;> constructor <;> nlinarith
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    refine ⟨(p.2 - y, x + h - p.1), ⟨((p.2 - y) / w, (x + h - p.1) / h), ?_, ?_⟩, ?_⟩
    · refine ⟨div_nonneg (by linarith) hw.le, (div_le_one hw).mpr (by linarith),
        div_nonneg (by linarith) hh.le, (div_le_one hh).mpr (by linarith)⟩
    · ext
      · exact mul_div_cancel₀ (p.2 - y) hw.ne'
      · exact mul_div_cancel₀ (x + h - p.1) hh.ne'
    · ext <;> dsimp <;> ring

lemma disjoint_interiors_of_boxes {r1 r2 : Rectangle} {x1 a1 y1 b1 x2 a2 y2 b2 : ℝ}
    (h1 : r1.toSet = Set.Icc x1 (x1 + a1) ×ˢ Set.Icc y1 (y1 + b1))
    (h2 : r2.toSet = Set.Icc x2 (x2 + a2) ×ˢ Set.Icc y2 (y2 + b2))
    (hsep : x1 + a1 ≤ x2 ∨ x2 + a2 ≤ x1 ∨ y1 + b1 ≤ y2 ∨ y2 + b2 ≤ y1) :
    interior r1.toSet ∩ interior r2.toSet = ∅ := by
  rw [h1, h2, interior_prod_eq, interior_prod_eq, interior_Icc, interior_Icc,
    interior_Icc, interior_Icc]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨⟨hx1l, hx1u⟩, ⟨hy1l, hy1u⟩⟩, ⟨⟨hx2l, hx2u⟩, ⟨hy2l, hy2u⟩⟩⟩
  rcases hsep with h | h | h | h <;> linarith

lemma dyadic_block_bounds (k n : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    2 ^ (Nat.log 2 (n / k)) * k ≤ n ∧ n < 2 ^ (Nat.log 2 (n / k) + 1) * k := by
  have hk0 : 0 < k := by omega
  have hdiv : 0 < n / k := Nat.div_pos hn hk0
  have h1 : 2 ^ Nat.log 2 (n / k) ≤ n / k := Nat.pow_log_le_self 2 (Nat.ne_of_gt hdiv)
  have h2 : n / k < 2 ^ (Nat.log 2 (n / k) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n / k)
  constructor
  · exact le_trans (Nat.mul_le_mul_right k h1) (Nat.div_mul_le_self n k)
  · have h3 : n < (n / k + 1) * k := by
      have hmod : n % k < k := Nat.mod_lt n hk0
      have hdm : k * (n / k) + n % k = n := Nat.div_add_mod n k
      have hmul : (n / k + 1) * k = k * (n / k) + k := by ring
      omega
    exact lt_of_lt_of_le h3 (Nat.mul_le_mul_right k h2)

lemma dyadic_x_step (k n : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    ((n - 2 ^ Nat.log 2 (n / k) * k : ℕ) : ℝ) / ((2 ^ Nat.log 2 (n / k) * k : ℕ) : ℝ) +
      1 / ((n : ℝ) + 1) ≤
    (((n - 2 ^ Nat.log 2 (n / k) * k : ℕ) : ℝ) + 1) / ((2 ^ Nat.log 2 (n / k) * k : ℕ) : ℝ) := by
  obtain ⟨hlo, _⟩ := dyadic_block_bounds k n hk hn
  set j := Nat.log 2 (n / k)
  have hpos_nat : 0 < 2 ^ j * k := Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)
  have hpos : (0 : ℝ) < ((2 ^ j * k : ℕ) : ℝ) := Nat.cast_pos.mpr hpos_nat
  have hle : ((2 ^ j * k : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
    have : (2 ^ j * k : ℕ) ≤ n + 1 := by omega
    exact_mod_cast this
  have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((2 ^ j * k : ℕ) : ℝ) :=
    one_div_le_one_div_of_le hpos hle
  rw [add_div]
  linarith

lemma dyadic_x_le_one (k n : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    (((n - 2 ^ Nat.log 2 (n / k) * k : ℕ) : ℝ) + 1) / ((2 ^ Nat.log 2 (n / k) * k : ℕ) : ℝ) ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := dyadic_block_bounds k n hk hn
  set j := Nat.log 2 (n / k)
  have hpos_nat : 0 < 2 ^ j * k := Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)
  have hpos : (0 : ℝ) < ((2 ^ j * k : ℕ) : ℝ) := Nat.cast_pos.mpr hpos_nat
  have hhi' : n < 2 * (2 ^ j * k) := by
    simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hhi
  have hq : n - 2 ^ j * k + 1 ≤ 2 ^ j * k := by omega
  have hqR : ((n - 2 ^ j * k : ℕ) : ℝ) + 1 ≤ ((2 ^ j * k : ℕ) : ℝ) := by exact_mod_cast hq
  exact (div_le_one hpos).mpr hqR

lemma dyadic_y_step (k n : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    (1 + 1 / (k : ℝ) + (2 / (k : ℝ)) * (1 - 1 / ((2 : ℝ) ^ Nat.log 2 (n / k)))) +
      1 / ((n : ℝ) + 2) ≤
    1 + 1 / (k : ℝ) + (2 / (k : ℝ)) * (1 - 1 / ((2 : ℝ) ^ (Nat.log 2 (n / k) + 1))) := by
  obtain ⟨hlo, _⟩ := dyadic_block_bounds k n hk hn
  set j := Nat.log 2 (n / k)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j * (k : ℝ) := mul_pos h2pos hkpos
  have hle : (2 : ℝ) ^ j * (k : ℝ) ≤ (n : ℝ) + 2 := by
    have : 2 ^ j * k ≤ n + 2 := by omega
    exact_mod_cast this
  have hinv : 1 / ((n : ℝ) + 2) ≤ 1 / ((2 : ℝ) ^ j * (k : ℝ)) :=
    one_div_le_one_div_of_le hpos hle
  have hid :
      (1 + 1 / (k : ℝ) + (2 / (k : ℝ)) * (1 - 1 / ((2 : ℝ) ^ j))) +
        1 / ((2 : ℝ) ^ j * (k : ℝ)) =
      1 + 1 / (k : ℝ) + (2 / (k : ℝ)) * (1 - 1 / ((2 : ℝ) ^ (j + 1))) := by
    rw [pow_succ]
    field_simp [hkpos.ne', h2pos.ne']
    ring
  linarith

lemma dyadic_y_ge_base (k j : ℕ) (hk : 1 ≤ k) :
    1 + 1 / (k : ℝ) ≤ 1 + 1 / (k : ℝ) + (2 / (k : ℝ)) * (1 - 1 / ((2 : ℝ) ^ j)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hinv : 1 / ((2 : ℝ) ^ j) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact h2ge
  have hnonneg : (0 : ℝ) ≤ (2 / (k : ℝ)) * (1 - 1 / ((2 : ℝ) ^ j)) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

lemma dyadic_y_mono (k j1 j2 : ℕ) (hk : 1 ≤ k) (hj : j1 ≤ j2) :
    1 + 1 / (k : ℝ) + (2 / (k : ℝ)) * (1 - 1 / ((2 : ℝ) ^ j1)) ≤
    1 + 1 / (k : ℝ) + (2 / (k : ℝ)) * (1 - 1 / ((2 : ℝ) ^ j2)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (2 : ℝ) ^ j1 ≤ (2 : ℝ) ^ j2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
  have hinv : 1 / ((2 : ℝ) ^ j2) ≤ 1 / ((2 : ℝ) ^ j1) :=
    one_div_le_one_div_of_le (by positivity) hpow
  have hmul : (2 / (k : ℝ)) * (1 - 1 / ((2 : ℝ) ^ j1)) ≤
      (2 / (k : ℝ)) * (1 - 1 / ((2 : ℝ) ^ j2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

lemma dyadic_y_le_top (k j : ℕ) (hk : 1 ≤ k) :
    1 + 1 / (k : ℝ) + (2 / (k : ℝ)) * (1 - 1 / ((2 : ℝ) ^ j)) ≤ 1 + 3 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv : (0 : ℝ) ≤ 1 / ((2 : ℝ) ^ j) := by positivity
  have hmul : (2 / (k : ℝ)) * (1 - 1 / ((2 : ℝ) ^ j)) ≤ 2 / (k : ℝ) := by
    calc (2 / (k : ℝ)) * (1 - 1 / ((2 : ℝ) ^ j))
        ≤ (2 / (k : ℝ)) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 / (k : ℝ) := mul_one _
  have hsum : 1 / (k : ℝ) + 2 / (k : ℝ) = 3 / (k : ℝ) := by ring
  linarith

theorem main : H1 → H2 → type_of% @Mathoverflow34145.rectangles_pack_unit_square := by
  intro h1 h2
  apply h2
  intro ε hε
  obtain ⟨k0, hk0⟩ := exists_nat_ge (3 / ε)
  let k : ℕ := max 1 k0
  have hk1 : 1 ≤ k := le_max_left 1 k0
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3k : 3 / (k : ℝ) ≤ ε := by
    have hk0le : (k0 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right 1 k0)
    have hle : 3 / ε ≤ (k : ℝ) := le_trans hk0 hk0le
    have hmul : 3 ≤ ε * (k : ℝ) := by
      have := (div_le_iff₀ hε).mp hle
      linarith
    exact (div_le_iff₀ hkpos).mpr hmul
  have h1k : 1 / (k : ℝ) ≤ ε := by
    have : 1 / (k : ℝ) ≤ 3 / (k : ℝ) := by
      exact div_le_div_of_nonneg_right (by norm_num) hkpos.le
    linarith
  obtain ⟨x, y, r, hbound, hsep⟩ := h1 k hk1
  let bx : ℕ → ℝ := fun n =>
    if n < k then x n
    else ((n - 2 ^ Nat.log 2 (n / k) * k : ℕ) : ℝ) / ((2 ^ Nat.log 2 (n / k) * k : ℕ) : ℝ)
  let bw : ℕ → ℝ := fun n =>
    if n < k then (if r n then 1 / ((n : ℝ) + 2) else 1 / ((n : ℝ) + 1))
    else 1 / ((n : ℝ) + 1)
  let by_ : ℕ → ℝ := fun n =>
    if n < k then y n
    else 1 + 1 / (k : ℝ) + (2 / (k : ℝ)) * (1 - 1 / ((2 : ℝ) ^ Nat.log 2 (n / k)))
  let bh : ℕ → ℝ := fun n =>
    if n < k then (if r n then 1 / ((n : ℝ) + 1) else 1 / ((n : ℝ) + 2))
    else 1 / ((n : ℝ) + 2)
  let c : Configuration :=
    { rect := fun n =>
        if n < k then
          if r n then
            Rectangle.mk (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 2))
              (x n + 1 / ((n : ℝ) + 2), y n) (Real.pi / 2 : ℝ)
          else
            Rectangle.mk (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 2)) (x n, y n) 0
        else
          Rectangle.mk (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 2))
            (((n - 2 ^ Nat.log 2 (n / k) * k : ℕ) : ℝ) / ((2 ^ Nat.log 2 (n / k) * k : ℕ) : ℝ),
              1 + 1 / (k : ℝ) + (2 / (k : ℝ)) * (1 - 1 / ((2 : ℝ) ^ Nat.log 2 (n / k)))) 0
      rect_width := fun n => by split_ifs <;> rfl
      rect_height := fun n => by split_ifs <;> rfl }
  have hbox : ∀ n : ℕ,
      (c.rect n).toSet = Set.Icc (bx n) (bx n + bw n) ×ˢ Set.Icc (by_ n) (by_ n + bh n) := by
    intro n
    have hw : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hh : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    by_cases hnk : n < k
    · cases hr : r n
      · simp only [c, bx, bw, by_, bh, hnk, hr, ↓reduceIte, Bool.false_eq_true]
        exact rect_toSet_zero _ _ _ _ hw hh
      · simp only [c, bx, bw, by_, bh, hnk, hr, ↓reduceIte]
        exact rect_toSet_pi_div_two _ _ _ _ hw hh
    · simp only [c, bx, bw, by_, bh, hnk, ↓reduceIte]
      exact rect_toSet_zero _ _ _ _ hw hh
  refine ⟨c, ?_, ?_⟩
  · intro n p hp
    rw [hbox n] at hp
    simp only [Set.mem_prod, Set.mem_Icc] at hp
    simp only [Set.mem_ofPred_eq]
    by_cases hnk : n < k
    · obtain ⟨hx0, hx1, hy0, hy1⟩ := hbound n hnk
      simp only [bx, bw, by_, bh, hnk, ↓reduceIte] at hp
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have hge : k ≤ n := Nat.le_of_not_lt hnk
      simp only [bx, bw, by_, bh, hnk, ↓reduceIte] at hp
      have hx0 : (0 : ℝ) ≤
          ((n - 2 ^ Nat.log 2 (n / k) * k : ℕ) : ℝ) / ((2 ^ Nat.log 2 (n / k) * k : ℕ) : ℝ) := by
        positivity
      have hx1 :
          ((n - 2 ^ Nat.log 2 (n / k) * k : ℕ) : ℝ) / ((2 ^ Nat.log 2 (n / k) * k : ℕ) : ℝ) +
            1 / ((n : ℝ) + 1) ≤ 1 :=
        le_trans (dyadic_x_step k n hk1 hge) (dyadic_x_le_one k n hk1 hge)
      have hy0 : 1 + 1 / (k : ℝ) ≤
          1 + 1 / (k : ℝ) + (2 / (k : ℝ)) * (1 - 1 / ((2 : ℝ) ^ Nat.log 2 (n / k))) :=
        dyadic_y_ge_base k (Nat.log 2 (n / k)) hk1
      have hy1 :
          (1 + 1 / (k : ℝ) + (2 / (k : ℝ)) * (1 - 1 / ((2 : ℝ) ^ Nat.log 2 (n / k)))) +
            1 / ((n : ℝ) + 2) ≤ 1 + 3 / (k : ℝ) :=
        le_trans (dyadic_y_step k n hk1 hge) (dyadic_y_le_top k (Nat.log 2 (n / k) + 1) hk1)
      have h1k_pos : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro m n hne
    apply disjoint_interiors_of_boxes (hbox m) (hbox n)
    by_cases hmk : m < k <;> by_cases hnk : n < k
    · simp only [bx, bw, by_, bh, hmk, hnk, ↓reduceIte]
      exact hsep m n hmk hnk hne
    · have hge : k ≤ n := Nat.le_of_not_lt hnk
      obtain ⟨_, _, _, hy1⟩ := hbound m hmk
      have hy0 := dyadic_y_ge_base k (Nat.log 2 (n / k)) hk1
      simp only [by_, bh, hmk, hnk, ↓reduceIte]
      exact Or.inr (Or.inr (Or.inl (le_trans hy1 hy0)))
    · have hge : k ≤ m := Nat.le_of_not_lt hmk
      obtain ⟨_, _, _, hy1⟩ := hbound n hnk
      have hy0 := dyadic_y_ge_base k (Nat.log 2 (m / k)) hk1
      simp only [by_, bh, hmk, hnk, ↓reduceIte]
      exact Or.inr (Or.inr (Or.inr (le_trans hy1 hy0)))
    · have hmg : k ≤ m := Nat.le_of_not_lt hmk
      have hng : k ≤ n := Nat.le_of_not_lt hnk
      simp only [bx, bw, by_, bh, hmk, hnk, ↓reduceIte]
      set jm := Nat.log 2 (m / k)
      set jn := Nat.log 2 (n / k)
      rcases lt_trichotomy jm jn with hlt | heq | hgt
      · have h1 := dyadic_y_step k m hk1 hmg
        have h2 := dyadic_y_mono k (jm + 1) jn hk1 hlt
        exact Or.inr (Or.inr (Or.inl (le_trans h1 h2)))
      · obtain ⟨hmlo, _⟩ := dyadic_block_bounds k m hk1 hmg
        obtain ⟨hnlo, _⟩ := dyadic_block_bounds k n hk1 hng
        change 2 ^ jm * k ≤ m at hmlo
        change 2 ^ jn * k ≤ n at hnlo
        have hpos_nat : 0 < 2 ^ jm * k := Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)
        have hpos : (0 : ℝ) < ((2 ^ jm * k : ℕ) : ℝ) := Nat.cast_pos.mpr hpos_nat
        rcases lt_or_gt_of_ne hne with hmn | hnm
        · have hstep := dyadic_x_step k m hk1 hmg
          change ((m - 2 ^ jm * k : ℕ) : ℝ) / ((2 ^ jm * k : ℕ) : ℝ) + 1 / ((m : ℝ) + 1) ≤
            (((m - 2 ^ jm * k : ℕ) : ℝ) + 1) / ((2 ^ jm * k : ℕ) : ℝ) at hstep
          have hqle : m - 2 ^ jm * k + 1 ≤ n - 2 ^ jm * k := by omega
          have hqR : ((m - 2 ^ jm * k : ℕ) : ℝ) + 1 ≤ ((n - 2 ^ jm * k : ℕ) : ℝ) := by
            exact_mod_cast hqle
          have hdiv :
              (((m - 2 ^ jm * k : ℕ) : ℝ) + 1) / ((2 ^ jm * k : ℕ) : ℝ) ≤
              ((n - 2 ^ jm * k : ℕ) : ℝ) / ((2 ^ jm * k : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hqR hpos.le
          rw [← heq]
          exact Or.inl (le_trans hstep hdiv)
        · have hstep := dyadic_x_step k n hk1 hng
          change ((n - 2 ^ jn * k : ℕ) : ℝ) / ((2 ^ jn * k : ℕ) : ℝ) + 1 / ((n : ℝ) + 1) ≤
            (((n - 2 ^ jn * k : ℕ) : ℝ) + 1) / ((2 ^ jn * k : ℕ) : ℝ) at hstep
          have hpos_nat_n : 0 < 2 ^ jn * k := Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)
          have hpos_n : (0 : ℝ) < ((2 ^ jn * k : ℕ) : ℝ) := Nat.cast_pos.mpr hpos_nat_n
          have hqle : n - 2 ^ jn * k + 1 ≤ m - 2 ^ jn * k := by omega
          have hqR : ((n - 2 ^ jn * k : ℕ) : ℝ) + 1 ≤ ((m - 2 ^ jn * k : ℕ) : ℝ) := by
            exact_mod_cast hqle
          have hdiv :
              (((n - 2 ^ jn * k : ℕ) : ℝ) + 1) / ((2 ^ jn * k : ℕ) : ℝ) ≤
              ((m - 2 ^ jn * k : ℕ) : ℝ) / ((2 ^ jn * k : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hqR hpos_n.le
          rw [heq]
          exact Or.inr (Or.inl (le_trans hstep hdiv))
      · have h1 := dyadic_y_step k n hk1 hng
        have h2 := dyadic_y_mono k (jn + 1) jm hk1 hgt
        exact Or.inr (Or.inr (Or.inr (le_trans h1 h2)))

end OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2
