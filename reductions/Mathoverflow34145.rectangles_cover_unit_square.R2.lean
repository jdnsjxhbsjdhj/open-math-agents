import FormalConjectures.Mathoverflow.«34145»

/-
# Even/odd parity strip reduction for the reciprocal rectangles

Place the first rectangle (`1 × 1/2`) across the lower half `[0, 1] × [0, 1/2]` of the unit square.
Split the remaining upper half `[0, 1] × [1/2, 1]` vertically at `x = 2 * (1 - Real.log 2)` into
two half-height strips:
- `[0, 2 * (1 - Real.log 2)] × [1/2, 1]` of area `1 - Real.log 2`, assigned to the odd-index
  rectangles `n = 2m + 1` (sizes `1/(2m+2) × 1/(2m+3)`),
- `[2 * (1 - Real.log 2), 1] × [1/2, 1]` of area `Real.log 2 - 1/2`, assigned to the even-index
  rectangles `n = 2m + 2` (sizes `1/(2m+3) × 1/(2m+4)`).

Each family has total area equal to the area of its assigned strip, and both strips are
strictly non-degenerate (`0 < 2 * (1 - Real.log 2)` and `0 < 2 * (Real.log 2 - 1 / 2)`).
The two independent covering hypotheses include all boundary points.
-/

-- Credit: @Shoomie

namespace OMA.R_Mathoverflow34145_rectangles_cover_unit_square_R2

open Real MeasureTheory Filter Mathoverflow34145

private theorem integral_alternating_remainder (N : ℕ) :
    Real.log 2 - ∑ m ∈ Finset.range N, ((1 / (2 * m + 1 : ℝ)) * (1 / (2 * m + 2))) =
      ∫ x in (0 : ℝ)..1, x ^ (2 * N) / (1 + x) := by
  have hlog : ∫ x in (0 : ℝ)..1, (1 + x)⁻¹ = Real.log 2 := by
    rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) (1 : ℝ)]
    rw [integral_inv_of_pos (by norm_num) (by norm_num)]
    norm_num
  have hpow : ∀ k : ℕ, ∫ x in (0 : ℝ)..1, (-x) ^ k = (-1 : ℝ) ^ k / (k + 1 : ℝ) := by
    intro k
    have hmul : (fun x : ℝ => (-x) ^ k) = (fun x : ℝ => (-1 : ℝ) ^ k * x ^ k) := by
      funext x
      rw [← mul_pow, neg_one_mul]
    rw [hmul, intervalIntegral.integral_const_mul, integral_pow]
    ring
  have hsum_eq :
      ∑ m ∈ Finset.range N, ((1 / (2 * m + 1 : ℝ)) * (1 / (2 * m + 2))) =
        ∑ k ∈ Finset.range (2 * N), (-1 : ℝ) ^ k / (k + 1 : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have heven : (-1 : ℝ) ^ (2 * N) = 1 := by simp [pow_mul]
      have hodd : (-1 : ℝ) ^ (2 * N + 1) = -1 := by simp [pow_succ, pow_mul]
      rw [heven, hodd]
      push_cast
      have h1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (2 * (N : ℝ) + 2) ≠ 0 := by positivity
      field_simp
      ring
  have hdecomp : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      (1 + x)⁻¹ = (∑ k ∈ Finset.range (2 * N), (-x) ^ k) + x ^ (2 * N) / (1 + x) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hpos : (1 + x) ≠ 0 := by linarith [hx.1]
    have hgeom : (∑ k ∈ Finset.range (2 * N), (-x) ^ k) * (1 + x) = 1 - x ^ (2 * N) := by
      have h := mul_geom_sum (-x) (2 * N)
      have heven : (-x) ^ (2 * N) = x ^ (2 * N) := by
        rw [pow_mul, neg_sq, ← pow_mul]
      rw [heven] at h
      linarith
    field_simp [hpos]
    linarith
  have hint_sum : IntervalIntegrable (fun x : ℝ => ∑ k ∈ Finset.range (2 * N), (-x) ^ k) volume 0 1 :=
    (continuous_finsetSum _ fun k _ => continuous_neg.pow k).intervalIntegrable 0 1
  have hint_rem : IntervalIntegrable (fun x : ℝ => x ^ (2 * N) / (1 + x)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (continuous_pow (2 * N)).continuousOn
      (continuous_const.add continuous_id).continuousOn
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    dsimp
    linarith [hx.1]
  have hint_eq : ∫ x in (0 : ℝ)..1, (1 + x)⁻¹ =
      (∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range (2 * N), (-x) ^ k) +
        ∫ x in (0 : ℝ)..1, x ^ (2 * N) / (1 + x) := by
    rw [intervalIntegral.integral_congr hdecomp, intervalIntegral.integral_add hint_sum hint_rem]
  have hint_fin : ∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range (2 * N), (-x) ^ k =
      ∑ k ∈ Finset.range (2 * N), (-1 : ℝ) ^ k / (k + 1 : ℝ) := by
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun k _ => hpow k
    · intro k _
      exact (continuous_neg.pow k).intervalIntegrable 0 1
  rw [hlog, hint_fin, ← hsum_eq] at hint_eq
  linarith

private theorem even_zero_area_hasSum :
    HasSum (fun m : ℕ => (1 / (2 * m + 1 : ℝ)) * (1 / (2 * m + 2))) (Real.log 2) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun m => by positivity) _).2 ?_
  have hrem : Tendsto (fun N : ℕ => ∫ x in (0 : ℝ)..1, x ^ (2 * N) / (1 + x)) atTop (nhds 0) := by
    refine squeeze_zero (g := fun N : ℕ => 1 / (2 * (N : ℝ) + 1)) (fun N => ?_) (fun N => ?_) ?_
    · refine intervalIntegral.integral_nonneg (by norm_num) fun x hx => ?_
      exact div_nonneg (pow_nonneg hx.1 _) (by linarith [hx.1])
    · calc
        ∫ x in (0 : ℝ)..1, x ^ (2 * N) / (1 + x)
            ≤ ∫ x in (0 : ℝ)..1, x ^ (2 * N) := by
          refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun x hx => ?_
          · apply ContinuousOn.intervalIntegrable
            apply ContinuousOn.div (continuous_pow (2 * N)).continuousOn
              (continuous_const.add continuous_id).continuousOn
            intro y hy
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
            dsimp
            linarith [hy.1]
          · exact (continuous_pow (2 * N)).intervalIntegrable 0 1
          · exact div_le_self (pow_nonneg hx.1 _) (by linarith [hx.1])
        _ = 1 / (2 * (N : ℝ) + 1) := by
          rw [integral_pow]
          push_cast
          ring
    · have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine squeeze_zero (fun N => by positivity) (fun N => ?_) h1
      have hle : (N : ℝ) + 1 ≤ 2 * (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      exact one_div_le_one_div_of_le (by positivity) hle
  have hsub : Tendsto (fun N : ℕ => Real.log 2 - ∫ x in (0 : ℝ)..1, x ^ (2 * N) / (1 + x))
      atTop (nhds (Real.log 2)) := by
    simpa using hrem.const_sub (Real.log 2)
  refine hsub.congr fun N => ?_
  linarith [integral_alternating_remainder N]

/-- The areas of the even-index rectangles `n = 2m + 2` sum to `Real.log 2 - 1 / 2`. -/
theorem even_index_area_hasSum :
    HasSum (fun m : ℕ => (1 / (2 * m + 3 : ℝ)) * (1 / (2 * m + 4))) (Real.log 2 - 1 / 2) := by
  have hshift := (hasSum_nat_add_iff' 1 (f := fun m : ℕ =>
    (1 / (2 * m + 1 : ℝ)) * (1 / (2 * m + 2)))).2 even_zero_area_hasSum
  have hf : (fun m : ℕ => (1 / (2 * (m + 1 : ℕ) + 1 : ℝ)) * (1 / (2 * (m + 1 : ℕ) + 2))) =
      (fun m : ℕ => (1 / (2 * m + 3 : ℝ)) * (1 / (2 * m + 4))) := by
    funext m
    push_cast
    ring
  have ha : Real.log 2 - ∑ i ∈ Finset.range 1, (1 / (2 * i + 1 : ℝ)) * (1 / (2 * i + 2)) =
      Real.log 2 - 1 / 2 := by
    simp
  rw [hf, ha] at hshift
  exact hshift

/-- The areas of the odd-index rectangles `n = 2m + 1` sum to `1 - Real.log 2`. -/
theorem odd_index_area_hasSum :
    HasSum (fun m : ℕ => (1 / (2 * m + 2 : ℝ)) * (1 / (2 * m + 3))) (1 - Real.log 2) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun m => by positivity) _).2 ?_
  have htot : ∀ N : ℕ,
      (∑ m ∈ Finset.range N, (1 / (2 * m + 1 : ℝ)) * (1 / (2 * m + 2))) +
        (∑ m ∈ Finset.range N, (1 / (2 * m + 2 : ℝ)) * (1 / (2 * m + 3))) =
          1 - 1 / (2 * (N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      push_cast
      have h1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (2 * (N : ℝ) + 2) ≠ 0 := by positivity
      have h3 : (2 * (N : ℝ) + 3) ≠ 0 := by positivity
      have hcomb :
          (1 / (2 * (N : ℝ) + 1) * (1 / (2 * (N : ℝ) + 2))) +
            (1 / (2 * (N : ℝ) + 2) * (1 / (2 * (N : ℝ) + 3))) =
              1 / (2 * (N : ℝ) + 1) - 1 / (2 * (N : ℝ) + 3) := by
        field_simp
        ring
      have h3' : 2 * ((N : ℝ) + 1) + 1 = 2 * (N : ℝ) + 3 := by ring
      rw [h3']
      linarith
  have heven := (hasSum_iff_tendsto_nat_of_nonneg (fun m => by positivity) _).1 even_zero_area_hasSum
  have htail : Tendsto (fun N : ℕ => 1 - 1 / (2 * (N : ℝ) + 1)) atTop (nhds 1) := by
    have h0 : Tendsto (fun N : ℕ => 1 / (2 * (N : ℝ) + 1)) atTop (nhds 0) := by
      refine squeeze_zero (fun N => by positivity) (fun N => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    simpa using h0.const_sub (1 : ℝ)
  have hdiff := htail.sub heven
  refine hdiff.congr fun N => ?_
  linarith [htot N]

theorem strip_widths_pos :
    0 < 2 * (1 - Real.log 2) ∧ 0 < 2 * (Real.log 2 - 1 / 2) := by
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem mem_standard_lower {x y : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1 / 2) :
    (x, y) ∈ (Rectangle.mk 1 (1 / 2) (0, 0) 0).toSet := by
  refine ⟨(x, y), ⟨(x, 2 * y), ⟨hx₀, hx₁, by linarith, by linarith⟩, ?_⟩, ?_⟩
  · unfold scale
    ext <;> dsimp <;> ring
  · simp [rigidMotion]

theorem translate_mem {r : Rectangle} {p : ℝ × ℝ} (hp : p ∈ r.toSet) (a b : ℝ) :
    (a + p.1, b + p.2) ∈
      ({r with start := (a + r.start.1, b + r.start.2)} : Rectangle).toSet := by
  rcases hp with ⟨q, hq, rfl⟩
  refine ⟨q, hq, ?_⟩
  unfold rigidMotion
  ext <;> dsimp <;> ring

/-- Cover `[0, 2 * (1 - Real.log 2)] × [0, 1 / 2]` using the odd-index rectangles `n = 2m + 1`. -/
def H1 : Prop :=
  ∃ c : Configuration, ∀ x y : ℝ,
    0 ≤ x → x ≤ 2 * (1 - Real.log 2) → 0 ≤ y → y ≤ 1 / 2 →
    ∃ m : ℕ, (x, y) ∈ (c.rect (2 * m + 1)).toSet

/-- Cover `[0, 2 * (Real.log 2 - 1 / 2)] × [0, 1 / 2]` using the even-index rectangles `n = 2m + 2`. -/
def H2 : Prop :=
  ∃ c : Configuration, ∀ x y : ℝ,
    0 ≤ x → x ≤ 2 * (Real.log 2 - 1 / 2) → 0 ≤ y → y ≤ 1 / 2 →
    ∃ m : ℕ, (x, y) ∈ (c.rect (2 * m + 2)).toSet

theorem main : H1 → H2 → type_of% @Mathoverflow34145.rectangles_cover_unit_square := by
  intro h1 h2
  obtain ⟨oddCfg, hodd⟩ := h1
  obtain ⟨evenCfg, heven⟩ := h2
  let place (n : ℕ) : Rectangle :=
    if n = 0 then ⟨1, 1 / 2, (0, 0), 0⟩
    else if n % 2 = 1 then
      {oddCfg.rect n with start := ((oddCfg.rect n).start.1, 1 / 2 + (oddCfg.rect n).start.2)}
    else
      {evenCfg.rect n with
        start := (2 * (1 - Real.log 2) + (evenCfg.rect n).start.1,
          1 / 2 + (evenCfg.rect n).start.2)}
  let c : Configuration := {
    rect := place
    rect_width := by
      intro n
      by_cases hn : n = 0
      · subst n
        norm_num [place]
      simp only [place, if_neg hn]
      split <;> first | exact oddCfg.rect_width n | exact evenCfg.rect_width n
    rect_height := by
      intro n
      by_cases hn : n = 0
      · subst n
        norm_num [place]
      simp only [place, if_neg hn]
      split <;> first | exact oddCfg.rect_height n | exact evenCfg.rect_height n }
  refine ⟨c, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hx', hy, hy'⟩
  by_cases hbot : y ≤ 1 / 2
  · exact ⟨0, by simpa [c, place] using mem_standard_lower hx hx' hy hbot⟩
  by_cases hleftx : x ≤ 2 * (1 - Real.log 2)
  · obtain ⟨m, hm⟩ := hodd x (y - 1 / 2) hx hleftx (by linarith) (by linarith)
    refine ⟨2 * m + 1, ?_⟩
    have h0 : 2 * m + 1 ≠ 0 := by omega
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    simpa [c, place, h0, hmod] using translate_mem hm 0 (1 / 2)
  · obtain ⟨m, hm⟩ := heven (x - 2 * (1 - Real.log 2)) (y - 1 / 2)
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨2 * m + 2, ?_⟩
    have h0 : 2 * m + 2 ≠ 0 := by omega
    have hmod : (2 * m + 2) % 2 ≠ 1 := by omega
    simpa [c, place, h0, hmod] using translate_mem hm (2 * (1 - Real.log 2)) (1 / 2)

end OMA.R_Mathoverflow34145_rectangles_cover_unit_square_R2
