import OMAReductions.R_Erdos218_erdos_218_variants_le_R1

/-! Compare the histograms of upward and downward jumps in consecutive prime gaps. -/

namespace OMA.R_Erdos218_erdos_218_variants_le_R1_H1_R1

open Filter Finset
open scoped Topology BigOperators
private noncomputable def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

private theorem bounded (x : ℝ) : |clip x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem oddClip (x : ℝ) : clip (-x) = -clip x := by
  unfold clip
  cases le_total x (-1) with
  | inl h => rw [min_eq_left (by linarith : 1 ≤ -x), min_eq_right (by linarith : x ≤ 1),
      max_eq_left h, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]; ring
  | inr h =>
    rcases le_total x 1 with h' | h'
    · rw [min_eq_right (by linarith : -x ≤ 1), min_eq_right h', max_eq_right h,
        max_eq_right (by linarith : -1 ≤ -x)]
    · rw [min_eq_right (by linarith : -x ≤ 1), min_eq_left h',
        max_eq_left (by linarith : -x ≤ -1), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]

private theorem selectJump (a b L : ℕ) (w : ℝ) :
    (∑ k ∈ range (L+1), clip (k / w) * (if b = a+k then (1 : ℝ) else 0)) =
      if a ≤ b ∧ b-a ≤ L then clip ((b-a : ℕ) / w) else 0 := by
  by_cases h : a ≤ b ∧ b-a ≤ L
  · rw [if_pos h, sum_eq_single_of_mem (b-a) (mem_range.mpr (by omega))]
    · rw [if_pos (by omega : b = a+(b-a)), mul_one]
    · intro k _ hk
      simp [show b ≠ a+k from by omega]
  · rw [if_neg h]
    apply sum_eq_zero
    intro k hk
    rw [mem_range] at hk
    simp [show b ≠ a+k from by omega]

private theorem errorBound (a b L : ℕ) (w : ℝ) :
    |clip (((b : ℝ)-a)/w) -
      ∑ k ∈ range (L+1), clip (k / w) *
        ((if b = a+k then (1 : ℝ) else 0) - (if a = b+k then 1 else 0))| ≤
      if L < max a b then (1 : ℝ) else 0 := by
  simp only [mul_sub, sum_sub_distrib, selectJump]
  rcases lt_trichotomy a b with h | h | h
  · rw [if_neg (by omega : ¬(b ≤ a ∧ a-b ≤ L))]
    split
    · rw [Nat.cast_sub h.le]
      simp
      split <;> norm_num
    · rw [if_pos (by omega : L < max a b), sub_zero, sub_zero]
      exact bounded _
  · subst b
    simp [clip]
    split <;> norm_num
  · rw [if_neg (by omega : ¬(a ≤ b ∧ b-a ≤ L))]
    split
    · rw [Nat.cast_sub h.le, ← neg_sub (a : ℝ) b, neg_div, oddClip]
      simp
      split <;> norm_num
    · rw [if_pos (by omega : L < max a b), sub_zero, sub_zero]
      exact bounded _

private theorem count (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ n ∈ range N, if P n then (1 : ℝ) else 0) = ((range N).filter P).card := by
  rw [← sum_filter]
  simp

/-- Total discrepancy of the two count histograms through log² N.
This asks for reflection symmetry in aggregate, allowing exceptional jump sizes. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ =>
    (∑ k ∈ range (⌊(Real.log N)^2⌋₊ + 1),
      |(((range N).filter fun n => primeGap (n+1) = primeGap n + k).card : ℝ) -
        ((range N).filter fun n => primeGap n = primeGap (n+1) + k).card|) / N)
    atTop (𝓝 0)

/-- Large gaps are sparse. This follows by summing gaps and using p_N = O(N log N). -/
def H2 : Prop :=
  Tendsto (fun N : ℕ =>
    (((range N).filter fun n =>
      ⌊(Real.log N)^2⌋₊ < max (primeGap n) (primeGap (n+1))).card : ℝ) / N)
    atTop (𝓝 0)


theorem main : H1 → H2 → OMA.R_Erdos218_erdos_218_variants_le_R1.H1 := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  unfold OMA.R_Erdos218_erdos_218_variants_le_R1.H1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  have ht := h₂.add h₁
  rw [zero_add] at ht
  refine squeeze_zero (fun _ => abs_nonneg _) ?_ ht
  intro N
  rw [abs_div, Nat.abs_cast, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let L := ⌊(Real.log N)^2⌋₊
  let w := Real.sqrt (Real.log N)
  let f := fun n : ℕ => clip (((primeGap (n+1) : ℝ) - primeGap n) / w)
  let g := fun n k : ℕ => clip (k / w) *
    ((if primeGap (n+1) = primeGap n+k then (1 : ℝ) else 0) -
     (if primeGap n = primeGap (n+1)+k then 1 else 0))
  let S := ∑ n ∈ range N, ∑ k ∈ range (L+1), g n k
  change |∑ n ∈ range N, f n| ≤ _
  rw [← sub_add_cancel (∑ n ∈ range N, f n) S]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold S
    rw [← sum_sub_distrib, ← count]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => errorBound _ _ L w)
  · unfold S
    rw [sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    unfold g
    rw [← mul_sum, sum_sub_distrib, count, count, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (bounded _)

end OMA.R_Erdos218_erdos_218_variants_le_R1_H1_R1
