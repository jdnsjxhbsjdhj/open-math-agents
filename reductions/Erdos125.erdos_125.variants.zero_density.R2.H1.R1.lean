import OMAReductions.R_Erdos125_erdos_125_variants_zero_density_R2

/-!
For each binary split, charge the square of the relative difference in pair counts.
Multiplying the corresponding factors along a path gives a weight W. The square-root
sum over the leaves can absorb this weight, by applying a two-variable inequality
at every internal node. Thus it suffices for the pair average of 1/W to tend to zero.
-/

namespace OMA.R_Erdos125_erdos_125_variants_zero_density_R2_H1_R1

open Nat Filter Finset Real

/-- Quantitative concavity at a single split. Squaring reduces this to the bound
`√(1-u) ≤ 1-u/2` for the squared relative difference u, followed by polynomial algebra. -/
def H1 : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    (1 + ((a - b) / (a + b)) ^ 2 / 8) * (√a + √b) ≤ √2 * √(a + b)

/-- Decay of the pair average of the product of local discounts. The two counts
used at level d are those of adjacent blocks of length 2^d having the same parent. -/
def H2 : Prop :=
  let r := fun n : ℕ => ((range (n + 1)).filter fun a =>
    (digits 3 a).toFinset ⊆ {0, 1} ∧ (digits 4 (n - a)).toFinset ⊆ {0, 1}).card
  let mass := fun d j : ℕ => ∑ i ∈ range (2 ^ d), (r (2 ^ d * j + i) : ℝ)
  let w := fun d j : ℕ =>
    let a := mass d (2 * j)
    let b := mass d (2 * j + 1)
    1 + ((a - b) / (a + b)) ^ 2 / 8
  ∀ m : ℕ, 0 < m → ∀ᶠ k : ℕ in atTop,
    (m : ℝ) * (∑ n ∈ range (2 ^ k), (r n : ℝ) /
      (∏ d ∈ range k, w d (n / 2 ^ (d + 1)))) ≤ ∑ n ∈ range (2 ^ k), (r n : ℝ)

lemma split_block (f : ℕ → ℝ) (k j : ℕ) :
    (∑ i ∈ range (2 ^ (k + 1)), f (2 ^ (k + 1) * j + i)) =
    (∑ i ∈ range (2 ^ k), f (2 ^ k * (2 * j) + i)) +
    (∑ i ∈ range (2 ^ k), f (2 ^ k * (2 * j + 1) + i)) := by
  rw [pow_succ, Nat.mul_two, sum_range_add]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> congr 1 <;> ring

lemma tree_bound (h : H1) (r : ℕ → ℕ) (k j : ℕ) :
    let mass := fun d t : ℕ => ∑ i ∈ range (2 ^ d), (r (2 ^ d * t + i) : ℝ)
    let w := fun d t : ℕ =>
      let a := mass d (2 * t)
      let b := mass d (2 * t + 1)
      1 + ((a - b) / (a + b)) ^ 2 / 8
    let W := fun l n : ℕ => ∏ d ∈ range l, w d (n / 2 ^ (d + 1))
    (∑ i ∈ range (2 ^ k), W k (2 ^ k * j + i) * √(r (2 ^ k * j + i) : ℝ)) ≤
      √((2 : ℝ) ^ k) * √(mass k j) := by
  intro mass w W
  induction k generalizing j with
  | zero => simp [W, mass]
  | succ k ih =>
    let F := fun n : ℕ => W k n * √(r n : ℝ)
    have hm : mass (k + 1) j = mass k (2 * j) + mass k (2 * j + 1) :=
      split_block (fun n => (r n : ℝ)) k j
    have hp (d t : ℕ) : 0 ≤ mass d t := by unfold mass; positivity
    have hw : 0 ≤ w k j := by unfold w; positivity
    calc
      _ = w k j * ∑ i ∈ range (2 ^ (k + 1)), F (2 ^ (k + 1) * j + i) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        have hd : (2 ^ (k + 1) * j + i) / 2 ^ (k + 1) = j := by
          rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (mem_range.mp hi), add_zero]
        unfold F W
        rw [prod_range_succ, hd]
        ring
      _ ≤ w k j * (√((2 : ℝ) ^ k) * √(mass k (2 * j)) +
          √((2 : ℝ) ^ k) * √(mass k (2 * j + 1))) := by
        rw [split_block F k j]
        exact mul_le_mul_of_nonneg_left (add_le_add (ih _) (ih _)) hw
      _ = √((2 : ℝ) ^ k) * (w k j * (√(mass k (2 * j)) + √(mass k (2 * j + 1)))) := by ring
      _ ≤ √((2 : ℝ) ^ k) * (√2 * √(mass k (2 * j) + mass k (2 * j + 1))) :=
        mul_le_mul_of_nonneg_left (h _ _ (hp _ _) (hp _ _)) (sqrt_nonneg _)
      _ = _ := by rw [hm, pow_succ, Real.sqrt_mul (by positivity), mul_assoc]

/-- For small W use the discount estimate. For large W use the geometric mean. -/
lemma overlap_point (m N T x W : ℝ) (hm : 0 ≤ m) (hN : 0 ≤ N) (hT : 0 ≤ T)
    (hx : 0 ≤ x) (hw : 0 < W) :
    m * min (N * x) T ≤ m ^ 2 * N * (x / W) + (√N * √T) * (W * √x) := by
  rcases le_total W m with h | h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    calc
      _ ≤ m * (N * x) := mul_le_mul_of_nonneg_left (min_le_left _ _) hm
      _ ≤ m ^ 2 * N * (x / W) := by
        rw [← mul_div_assoc, le_div_iff₀ hw]
        calc
          _ ≤ m * (N * x) * m := mul_le_mul_of_nonneg_left h (by positivity)
          _ = _ := by ring
  · apply le_add_of_nonneg_of_le (by positivity)
    have hmin : min (N * x) T ≤ √(N * x * T) := by
      apply Real.le_sqrt_of_sq_le
      rw [sq]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) (by positivity)
    calc
      _ ≤ W * √(N * x * T) := mul_le_mul h hmin (by positivity) hw.le
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hN]; ring

lemma overlap_bound (N T q : ℕ) (r : ℕ → ℕ) (W : ℕ → ℝ)
    (hw : ∀ n : ℕ, 0 < W n)
    (htree : (∑ n ∈ range N, W n * √(r n : ℝ)) ≤ √(N : ℝ) * √(T : ℝ))
    (hdisc : (2 * (q : ℝ)) ^ 2 * (∑ n ∈ range N, (r n : ℝ) / W n) ≤ (T : ℝ)) :
    q * (∑ n ∈ range N, min (N * r n) T) ≤ N * T := by
  let m : ℝ := 2 * q
  have h : m * (∑ n ∈ range N, min ((N : ℝ) * r n) (T : ℝ)) ≤
      2 * ((N : ℝ) * T) := by
    calc
      _ ≤ m ^ 2 * N * (∑ n ∈ range N, (r n : ℝ) / W n) +
          (√(N : ℝ) * √(T : ℝ)) * (∑ n ∈ range N, W n * √(r n : ℝ)) := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_le_sum fun n _ => overlap_point _ _ _ _ _ (by unfold m; positivity)
          (by positivity) (by positivity) (by positivity) (hw n)
      _ ≤ (N : ℝ) * T + (√(N : ℝ) * √(T : ℝ)) * (√(N : ℝ) * √(T : ℝ)) := by
        apply _root_.add_le_add
        · rw [mul_comm (m ^ 2), mul_assoc]
          exact mul_le_mul_of_nonneg_left hdisc (by positivity)
        · exact mul_le_mul_of_nonneg_left htree (by positivity)
      _ = _ := by
        rw [← sq, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
  unfold m at h
  rw [mul_assoc] at h
  have hh := le_of_mul_le_mul_left h (by norm_num : (0 : ℝ) < 2)
  exact_mod_cast hh

lemma extract_set (N T q : ℕ) (r : ℕ → ℕ) (hn : 0 < N) (ht : 0 < T)
    (h : q * (∑ n ∈ range N, min (N * r n) T) ≤ N * T) :
    ∃ E : Finset ℕ, q * E.card ≤ N ∧ q * (∑ n ∈ range N \ E, r n) ≤ T := by
  let E := (range N).filter fun n => T ≤ N * r n
  refine ⟨E, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ ht
    rw [Nat.mul_assoc]
    refine le_trans (Nat.mul_le_mul_left q ?_) h
    calc
      E.card * T = ∑ _n ∈ E, T := by simp
      _ = ∑ n ∈ E, min (N * r n) T := sum_congr rfl fun n hn' =>
        (min_eq_right (mem_filter.mp hn').2).symm
      _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)
  · apply Nat.le_of_mul_le_mul_left _ hn
    rw [Nat.mul_left_comm]
    refine le_trans (Nat.mul_le_mul_left q ?_) h
    rw [mul_sum]
    calc
      _ = ∑ n ∈ range N \ E, min (N * r n) T := by
        apply sum_congr rfl
        intro n hn'
        obtain ⟨hi, he⟩ := mem_sdiff.mp hn'
        exact (min_eq_left (le_of_not_ge fun hge => he (mem_filter.mpr ⟨hi, hge⟩))).symm
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset

theorem main : H1 → H2 → OMA.R_Erdos125_erdos_125_variants_zero_density_R2.H1 := by
  intro h1 h2
  let r := fun n : ℕ => ((range (n + 1)).filter fun a =>
    (digits 3 a).toFinset ⊆ {0, 1} ∧ (digits 4 (n - a)).toFinset ⊆ {0, 1}).card
  let mass := fun d j : ℕ => ∑ i ∈ range (2 ^ d), (r (2 ^ d * j + i) : ℝ)
  let w := fun d j : ℕ =>
    let a := mass d (2 * j)
    let b := mass d (2 * j + 1)
    1 + ((a - b) / (a + b)) ^ 2 / 8
  intro q hq
  filter_upwards [h2 ((2 * q) ^ 2) (by positivity)] with k hk
  let N : ℕ := 2 ^ k
  let T := ∑ n ∈ range N, r n
  let W := fun n : ℕ => ∏ d ∈ range k, w d (n / 2 ^ (d + 1))
  have hn : 0 < N := by unfold N; positivity
  have ht : 0 < T := sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_range.mpr hn,
    card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_range.mpr (by decide), by simp, by simp⟩⟩⟩
  apply extract_set N T q r hn ht
  apply overlap_bound N T q r W
  · intro n
    exact prod_pos fun d _ => by unfold w; positivity
  · simpa only [W, w, mass, T, N, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat,
      Nat.mul_zero, Nat.zero_add] using tree_bound h1 r k 0
  · change (((2 * q) ^ 2 : ℕ) : ℝ) * (∑ n ∈ range N, (r n : ℝ) / W n) ≤
      ∑ n ∈ range N, (r n : ℝ) at hk
    simpa only [T, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using hk

end OMA.R_Erdos125_erdos_125_variants_zero_density_R2_H1_R1
