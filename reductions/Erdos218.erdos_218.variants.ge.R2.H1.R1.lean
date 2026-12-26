import OMAReductions.R_Erdos218_erdos_218_variants_ge_R2

namespace OMA.R_Erdos218_erdos_218_variants_ge_R2_H1_R1

open Finset Filter
open scoped Topology


-- Exchange symmetry on a single fixed rectangle away from the diagonal.
def H1 : Prop :=
  let cutoff (N : ℕ) : ℕ := (N + 1).nth Nat.Prime / N + 1
  let bin (T k a : ℕ) : ℕ := a * k / (T + 1)
  let rect (k j a b : ℕ) : ℝ :=
    if a = j ∧ j < b ∧ b < k then 1 else 0
  let flux (k j a b : ℕ) : ℝ := rect k j b a - rect k j a b
  let total (g : ℕ → ℕ) (N T k : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
    ∑ i ∈ range N, F (bin T k (g i)) (bin T k (g (i+1)))
  ∀ k j : ℕ, j < k → Tendsto (fun N : ℕ =>
    total primeGap N (cutoff N) k (flux k j) / N) atTop (𝓝 0)

-- Arbitrarily fine control of diagonal mass along a choice of partitions.
def H2 : Prop :=
  let cutoff (N : ℕ) : ℕ := (N + 1).nth Nat.Prime / N + 1
  let bin (T k a : ℕ) : ℕ := a * k / (T + 1)
  let collision (k a b : ℕ) : ℝ := if a = b ∧ a < k then 1 else 0
  let total (g : ℕ → ℕ) (N T k : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
    ∑ i ∈ range N, F (bin T k (g i)) (bin T k (g (i+1)))
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 0 < k ∧ ∀ᶠ N : ℕ in atTop,
    total primeGap N (cutoff N) k (collision k) / N < δ

-- Deterministic discretization estimate for arbitrary gap sequences.
def H3 : Prop :=
  let bin (T k a : ℕ) : ℕ := a * k / (T + 1)
  let rect (k j a b : ℕ) : ℝ :=
    if a = j ∧ j < b ∧ b < k then 1 else 0
  let flux (k j a b : ℕ) : ℝ := rect k j b a - rect k j a b
  let collision (k a b : ℕ) : ℝ := if a = b ∧ a < k then 1 else 0
  let total (g : ℕ → ℕ) (N T k : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
    ∑ i ∈ range N, F (bin T k (g i)) (bin T k (g (i+1)))
  let score (T a b : ℕ) : ℝ :=
    if max a b ≤ T then (if b ≤ a then 1 else -1) else 0
  ∀ (g : ℕ → ℕ) (N T k : ℕ), 0 < k →
    |(∑ i ∈ range N, score T (g i) (g (i+1))) -
      ∑ j ∈ range k, total g N T k (flux k j)| ≤ total g N T k (collision k)

lemma rect_sum (k a b : ℕ) :
  let rect (k j a b : ℕ) : ℝ :=
    if a = j ∧ j < b ∧ b < k then 1 else 0
  (∑ j ∈ range k, rect k j a b) = if a < b ∧ b < k then 1 else 0 := by
  intro rect
  by_cases ha : a < k
  · rw [sum_eq_single_of_mem a (mem_range.mpr ha)]
    · simp [rect]
    · intro j _ hj
      simp [rect, Ne.symm hj]
  · have hz : ∀ j ∈ range k, rect k j a b = 0 := by
      intro j hj
      have h : a ≠ j := by have := mem_range.mp hj; omega
      simp [rect, h]
    rw [sum_eq_zero hz, if_neg (by omega)]

lemma point (T k a b : ℕ) (hk : 0 < k) :
  let bin (T k a : ℕ) : ℕ := a * k / (T + 1)
  let rect (k j a b : ℕ) : ℝ :=
    if a = j ∧ j < b ∧ b < k then 1 else 0
  let flux (k j a b : ℕ) : ℝ := rect k j b a - rect k j a b
  let collision (k a b : ℕ) : ℝ := if a = b ∧ a < k then 1 else 0
  let score (T a b : ℕ) : ℝ :=
    if max a b ≤ T then (if b ≤ a then 1 else -1) else 0
  |score T a b - ∑ j ∈ range k, flux k j (bin T k a) (bin T k b)| ≤
      collision k (bin T k a) (bin T k b) := by
  intro bin rect flux collision score
  have cut (x : ℕ) : bin T k x < k ↔ x ≤ T := by
    unfold bin
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm k, Nat.mul_lt_mul_right hk]
    omega
  have mono : Monotone (bin T k) := fun _ _ h =>
    Nat.div_le_div_right (Nat.mul_le_mul_right k h)
  simp only [flux, sum_sub_distrib, show ∀ x y : ℕ, (∑ j ∈ range k, rect k j x y) = (if x < y ∧ y < k then 1 else 0) from rect_sum k, collision, score, max_le_iff, cut]
  have hab : a ≤ b → bin T k a ≤ bin T k b := fun h => mono h
  have hba : b ≤ a → bin T k b ≤ bin T k a := fun h => mono h
  rcases le_total a b with h | h
  · have := mono h
    have ha := cut a
    have hb := cut b
    split_ifs <;> first | omega | norm_num
  · have := mono h
    have ha := cut a
    have hb := cut b
    split_ifs <;> first | omega | norm_num

theorem discretization : H3 := by
  unfold H3
  intro bin rect flux collision total score g N T k hk
  unfold total
  rw [sum_comm (s := range k), ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => point T k _ _ hk)

theorem main : H1 → H2 → H3 → OMA.R_Erdos218_erdos_218_variants_ge_R2.H1 := by
  intro h1 h2 h3
  let cutoff (N : ℕ) : ℕ := (N + 1).nth Nat.Prime / N + 1
  let bin (T k a : ℕ) : ℕ := a * k / (T + 1)
  let rect (k j a b : ℕ) : ℝ :=
    if a = j ∧ j < b ∧ b < k then 1 else 0
  let flux (k j a b : ℕ) : ℝ := rect k j b a - rect k j a b
  let collision (k a b : ℕ) : ℝ := if a = b ∧ a < k then 1 else 0
  let total (g : ℕ → ℕ) (N T k : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
    ∑ i ∈ range N, F (bin T k (g i)) (bin T k (g (i+1)))
  let score (T a b : ℕ) : ℝ :=
    if max a b ≤ T then (if b ≤ a then 1 else -1) else 0
  apply Metric.tendsto_nhds.mpr
  intro ε he
  change ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 0 < k ∧ ∀ᶠ N : ℕ in atTop,
    total primeGap N (cutoff N) k (collision k) / N < δ at h2
  obtain ⟨k, hk, hc⟩ := h2 (ε / 2) (by positivity)
  have ht : Tendsto (fun N : ℕ =>
      ∑ j ∈ range k, total primeGap N (cutoff N) k (flux k j) / N) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum (range k) (fun j hj => h1 k j (mem_range.mp hj))
  filter_upwards [hc, Metric.tendsto_nhds.mp ht (ε / 2) (by positivity)] with N hn hs
  rw [Real.dist_eq, sub_zero, ← sum_div] at hs
  rw [Real.dist_eq, sub_zero]
  let S := ∑ i ∈ range N, score (cutoff N) (primeGap i) (primeGap (i+1))
  let F := ∑ j ∈ range k, total primeGap N (cutoff N) k (flux k j)
  have hd : |S / N - F / N| < ε / 2 := by
    rw [← sub_div, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ N from Nat.cast_nonneg N)]
    exact (div_le_div_of_nonneg_right (h3 primeGap N (cutoff N) k hk)
      (Nat.cast_nonneg N)).trans_lt hn
  change |S / N| < ε
  change |F / N| < ε / 2 at hs
  rw [abs_lt] at hd hs ⊢
  constructor <;> linarith

end OMA.R_Erdos218_erdos_218_variants_ge_R2_H1_R1
