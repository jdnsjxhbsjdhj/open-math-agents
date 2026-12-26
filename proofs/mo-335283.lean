import OMAStatements.S_mo_335283
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Proof for mo-335283 (Partial: Ramanujan's Third-Order Mock Theta Functions `f` and `φ`)

Proves `OMA.S_mo_335283.main`:
1. Lower bounds `1 - ‖q‖ ≤ ‖1 + q ^ k‖` and `1 - ‖q‖ ^ 2 ≤ ‖1 + q ^ (2 * k)‖` for `‖q‖ < 1`, `k ≥ 1`.
2. Summability of `mockFTerm q` and `mockPhiTerm q` on the open unit disk via comparison
   with the geometric series `(1 / 2) ^ n`, using `‖q‖ ^ n → 0`.
3. Evaluation at `q = 0`: both `∑' n, mockFTerm 0 n = 1` and `∑' n, mockPhiTerm 0 n = 1`.
-/

open OMA.S_mo_335283 Filter Topology

private theorem norm_one_add_pow_ge {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 1 ≤ m) :
    1 - ‖q‖ ≤ ‖1 + q ^ m‖ := by
  have h1 : ‖(1 : ℂ)‖ - ‖-q ^ m‖ ≤ ‖(1 : ℂ) - (-q ^ m)‖ := norm_sub_norm_le 1 (-q ^ m)
  rw [sub_neg_eq_add, norm_one, norm_neg, norm_pow] at h1
  have hpow : ‖q‖ ^ m ≤ ‖q‖ := by
    calc ‖q‖ ^ m ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg q) (le_of_lt hq) hm
      _ = ‖q‖ := pow_one _
  linarith

private theorem norm_one_add_even_pow_ge {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    1 - ‖q‖ ^ 2 ≤ ‖1 + q ^ (2 * k)‖ := by
  have h1 : ‖(1 : ℂ)‖ - ‖-q ^ (2 * k)‖ ≤ ‖(1 : ℂ) - (-q ^ (2 * k))‖ := norm_sub_norm_le 1 (-q ^ (2 * k))
  rw [sub_neg_eq_add, norm_one, norm_neg, norm_pow] at h1
  have hpow : ‖q‖ ^ (2 * k) ≤ ‖q‖ ^ 2 :=
    pow_le_pow_of_le_one (norm_nonneg q) (le_of_lt hq) (by omega)
  linarith

private theorem summable_of_eventually_le_half_pow {f : ℕ → ℂ}
    (h : ∀ᶠ n in atTop, ‖f n‖ ≤ ((1 : ℝ) / 2) ^ n) : Summable f := by
  have hgeom : Summable (fun n : ℕ => ((1 : ℝ) / 2) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact Summable.of_norm_bounded_eventually hgeom (by rwa [Nat.cofinite_eq_atTop])

private theorem mockF_summable {q : ℂ} (hq : ‖q‖ < 1) : Summable (mockFTerm q) := by
  set r : ℝ := ‖q‖ with hr_def
  have hpos : 0 < (1 - r) ^ 2 / 2 := by
    have : 0 < 1 - r := by linarith
    positivity
  have htend : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  have hev : ∀ᶠ n in atTop, r ^ n ≤ (1 - r) ^ 2 / 2 := by
    filter_upwards [htend.eventually (gt_mem_nhds hpos)] with n hn
    exact le_of_lt hn
  refine summable_of_eventually_le_half_pow ?_
  filter_upwards [hev] with n hn
  have hden_ge : (1 - r) ^ (2 * n) ≤ ‖∏ k ∈ Finset.Icc 1 n, (1 + q ^ k) ^ 2‖ := by
    rw [norm_prod]
    calc (1 - r) ^ (2 * n)
        = ((1 - r) ^ 2) ^ n := by rw [pow_mul]
      _ = ∏ _k ∈ Finset.Icc 1 n, (1 - r) ^ 2 := by simp [Nat.card_Icc]
      _ ≤ ∏ k ∈ Finset.Icc 1 n, ‖(1 + q ^ k) ^ 2‖ := by
          refine Finset.prod_le_prod (fun _ _ => by positivity) ?_
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [norm_pow]
          exact pow_le_pow_left₀ (by linarith) (norm_one_add_pow_ge hq hk1) 2
  have hden_pos : 0 < (1 - r) ^ (2 * n) := by
    have : 0 < 1 - r := by linarith
    positivity
  rw [mockFTerm, norm_div, norm_pow, ← hr_def]
  calc r ^ (n ^ 2) / ‖∏ k ∈ Finset.Icc 1 n, (1 + q ^ k) ^ 2‖
      ≤ r ^ (n ^ 2) / (1 - r) ^ (2 * n) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    _ = (r ^ n / (1 - r) ^ 2) ^ n := by
        rw [div_pow, ← pow_mul, ← pow_mul, sq]
    _ ≤ ((1 : ℝ) / 2) ^ n := by
        refine pow_le_pow_left₀ (by positivity) ?_ n
        have hsq_pos : 0 < (1 - r) ^ 2 := by
          have : 0 < 1 - r := by linarith
          positivity
        rw [div_le_div_iff₀ hsq_pos (by norm_num : (0 : ℝ) < 2)]
        linarith

private theorem mockPhi_summable {q : ℂ} (hq : ‖q‖ < 1) : Summable (mockPhiTerm q) := by
  set r : ℝ := ‖q‖ with hr_def
  have hpos : 0 < (1 - r ^ 2) / 2 := by
    have hsq : r ^ 2 < 1 := by nlinarith [norm_nonneg q]
    linarith
  have htend : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  have hev : ∀ᶠ n in atTop, r ^ n ≤ (1 - r ^ 2) / 2 := by
    filter_upwards [htend.eventually (gt_mem_nhds hpos)] with n hn
    exact le_of_lt hn
  refine summable_of_eventually_le_half_pow ?_
  filter_upwards [hev] with n hn
  have hden_ge : (1 - r ^ 2) ^ n ≤ ‖∏ k ∈ Finset.Icc 1 n, (1 + q ^ (2 * k))‖ := by
    rw [norm_prod]
    calc (1 - r ^ 2) ^ n
        = ∏ _k ∈ Finset.Icc 1 n, (1 - r ^ 2) := by simp [Nat.card_Icc]
      _ ≤ ∏ k ∈ Finset.Icc 1 n, ‖1 + q ^ (2 * k)‖ := by
          refine Finset.prod_le_prod (fun _ _ => by nlinarith [norm_nonneg q]) ?_
          intro k hk
          exact norm_one_add_even_pow_ge hq (Finset.mem_Icc.mp hk).1
  have hden_pos : 0 < (1 - r ^ 2) ^ n := by
    have hsq : r ^ 2 < 1 := by nlinarith [norm_nonneg q]
    positivity
  rw [mockPhiTerm, norm_div, norm_pow, ← hr_def]
  calc r ^ (n ^ 2) / ‖∏ k ∈ Finset.Icc 1 n, (1 + q ^ (2 * k))‖
      ≤ r ^ (n ^ 2) / (1 - r ^ 2) ^ n :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    _ = (r ^ n / (1 - r ^ 2)) ^ n := by
        rw [div_pow, ← pow_mul, sq]
    _ ≤ ((1 : ℝ) / 2) ^ n := by
        have hsq : r ^ 2 < 1 := by nlinarith [norm_nonneg q]
        refine pow_le_pow_left₀ (div_nonneg (pow_nonneg (norm_nonneg q) n) (by linarith)) ?_ n
        rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
        linarith

theorem OMA.solution : type_of% @OMA.S_mo_335283.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    refine ⟨?_, mockF_summable hq, mockPhi_summable hq⟩
    intro k hk
    have h1 := norm_one_add_pow_ge hq hk
    have h1ne : 1 + q ^ k ≠ 0 := by
      intro hz
      have : ‖1 + q ^ k‖ = 0 := by simp [hz]
      linarith
    have h2 := norm_one_add_even_pow_ge hq hk
    have h2ne : 1 + q ^ (2 * k) ≠ 0 := by
      intro hz
      have : ‖1 + q ^ (2 * k)‖ = 0 := by simp [hz]
      have hsq : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q]
      linarith
    exact ⟨h1, h1ne, h2, h2ne⟩
  · rw [tsum_eq_single 0]
    · simp [mockFTerm]
    · intro n hn
      have hnsq : n ^ 2 ≠ 0 := by positivity
      simp [mockFTerm, zero_pow hnsq]
  · rw [tsum_eq_single 0]
    · simp [mockPhiTerm]
    · intro n hn
      have hnsq : n ^ 2 ≠ 0 := by positivity
      simp [mockPhiTerm, zero_pow hnsq]
