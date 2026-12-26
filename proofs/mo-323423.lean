import OMAStatements.S_mo_323423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323423.main := by
  intro A _ hna h1
  have hnsmul : ∀ (m : ℕ) (x : A), ‖m • x‖ ≤ ‖x‖ := by
    intro m x
    induction m with
    | zero => simp [norm_nonneg]
    | succ m ih =>
      rw [succ_nsmul]
      exact le_trans (hna _ _) (max_le ih le_rfl)
  have hsum : ∀ (s : Finset ℕ) (F : ℕ → A) (c : ℝ), 0 ≤ c →
      (∀ k ∈ s, ‖F k‖ ≤ c) → ‖∑ k ∈ s, F k‖ ≤ c := by
    intro s F c hc
    induction s using Finset.cons_induction with
    | empty => intro _; simpa using hc
    | cons a s ha ih =>
      intro hall
      rw [Finset.sum_cons]
      exact le_trans (hna _ _)
        (max_le (hall a (Finset.mem_cons_self a s))
          (ih fun k hk ↦ hall k (Finset.mem_cons_of_mem hk)))
  let P : A → Prop := fun a ↦ ∃ C : ℝ, ∀ n : ℕ, ‖a ^ n‖ ≤ C
  have hzero : P 0 := ⟨1, fun n ↦ by
    cases n with
    | zero => simpa using h1
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]⟩
  have hone : P 1 := ⟨1, fun n ↦ by simpa using h1⟩
  have hneg : ∀ {a : A}, P a → P (-a) := by
    rintro a ⟨C, hC⟩
    refine ⟨C, fun n ↦ ?_⟩
    rcases neg_one_pow_eq_or A n with h | h
    · rw [neg_pow, h, one_mul]; exact hC n
    · rw [neg_pow, h, neg_one_mul, norm_neg]; exact hC n
  have hmul : ∀ {a b : A}, P a → P b → P (a * b) := by
    rintro a b ⟨Ca, hCa⟩ ⟨Cb, hCb⟩
    refine ⟨Ca * Cb, fun n ↦ ?_⟩
    rw [mul_pow]
    calc ‖a ^ n * b ^ n‖
        ≤ ‖a ^ n‖ * ‖b ^ n‖ := norm_mul_le _ _
      _ ≤ Ca * Cb := mul_le_mul (hCa n) (hCb n) (norm_nonneg _) (le_trans (norm_nonneg _) (hCa 0))
  have hadd : ∀ {a b : A}, P a → P b → P (a + b) := by
    rintro a b ⟨Ca, hCa⟩ ⟨Cb, hCb⟩
    have hCa0 : 0 ≤ Ca := le_trans (norm_nonneg _) (hCa 0)
    have hCb0 : 0 ≤ Cb := le_trans (norm_nonneg _) (hCb 0)
    refine ⟨Ca * Cb, fun n ↦ ?_⟩
    rw [add_pow]
    refine hsum _ _ (Ca * Cb) (mul_nonneg hCa0 hCb0) fun k _ ↦ ?_
    have heq : a ^ k * b ^ (n - k) * (n.choose k : A) = n.choose k • (a ^ k * b ^ (n - k)) := by
      rw [mul_comm, nsmul_eq_mul]
    rw [heq]
    calc ‖n.choose k • (a ^ k * b ^ (n - k))‖
        ≤ ‖a ^ k * b ^ (n - k)‖ := hnsmul _ _
      _ ≤ ‖a ^ k‖ * ‖b ^ (n - k)‖ := norm_mul_le _ _
      _ ≤ Ca * Cb := mul_le_mul (hCa k) (hCb (n - k)) (norm_nonneg _) hCa0
  exact ⟨{ carrier := {a | P a}, mul_mem' := hmul, one_mem' := hone, add_mem' := hadd, zero_mem' := hzero, neg_mem' := hneg }, fun _ ↦ Iff.rfl⟩
