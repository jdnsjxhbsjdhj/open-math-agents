import OMAStatements.S_mo_472479
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_472479

lemma collatz_pos (n : ℕ) (h : 1 ≤ n) : 1 ≤ collatz n := by
  unfold collatz
  split_ifs <;> omega

lemma iter_pos (k : ℕ) : ∀ n : ℕ, 1 ≤ n → 1 ≤ collatz^[k] n := by
  induction k with
  | zero => intro n h; simpa using h
  | succ k ih =>
    intro n h
    rw [Function.iterate_succ_apply]
    exact ih _ (collatz_pos n h)

lemma parity_modEq (k : ℕ) : ∀ m n : ℕ,
    (∀ i < k, (shortcutCollatz^[i] m) % 2 = (shortcutCollatz^[i] n) % 2) →
    m ≡ n [MOD 2 ^ k] := by
  induction k with
  | zero => intro m n _; simpa using Nat.modEq_one
  | succ k ih =>
    intro m n h
    have h0 : m % 2 = n % 2 := by simpa using h 0 (Nat.succ_pos k)
    have h1 : shortcutCollatz m ≡ shortcutCollatz n [MOD 2 ^ k] := by
      apply ih
      intro i hi
      simpa only [Function.iterate_succ_apply] using h (i + 1) (by omega)
    have h2 := Nat.ModEq.mul_left' 2 h1
    rw [← pow_succ'] at h2
    unfold shortcutCollatz at h2
    by_cases hm : m % 2 = 0
    · have hn : n % 2 = 0 := by omega
      rw [if_pos hm, if_pos hn, show 2 * (m / 2) = m by omega,
        show 2 * (n / 2) = n by omega] at h2
      exact h2
    · have hn : ¬ n % 2 = 0 := by omega
      rw [if_neg hm, if_neg hn, show 2 * ((3 * m + 1) / 2) = 3 * m + 1 by omega,
        show 2 * ((3 * n + 1) / 2) = 3 * n + 1 by omega] at h2
      have h3 := Nat.ModEq.add_right_cancel' 1 h2
      exact Nat.ModEq.cancel_left_of_coprime
        (Nat.Coprime.pow_left _ (by norm_num)) h3

end OMA_Helpers

open OMA.S_mo_472479 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_472479.main := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h n hn
    obtain ⟨k, hk⟩ := h n (by omega)
    exact ⟨k, by omega⟩
  · intro h n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h1 : n = 1
      · exact ⟨0, by simpa using h1⟩
      · obtain ⟨k, hk⟩ := h n (by omega)
        obtain ⟨j, hj⟩ := ih _ hk (iter_pos k n hn)
        exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩
  · intro k
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp⟩
    intro m n h
    apply Fin.ext
    have h2 : m.1 ≡ n.1 [MOD 2 ^ k] := by
      apply parity_modEq
      intro i hi
      have h3 := congrFun h ⟨i, hi⟩
      simp only [parityVec, decide_eq_decide] at h3
      omega
    exact Nat.ModEq.eq_of_lt_of_lt h2 m.2 n.2
