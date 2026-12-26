import OMAStatements.S_mo_452677
import Mathlib

namespace OMA_Helpers

lemma step (n : ℕ) :
    (∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ (n + 1 - k) * (k : ℤ)) =
      ((n : ℤ) + 1) - ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * (k : ℤ) := by
  rw [Finset.sum_range_succ]
  have h : (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + 1 - k) * (k : ℤ)) =
      - ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * (k : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := by
      have := Finset.mem_range.mp hk
      omega
    rw [Nat.succ_sub hk', pow_succ]
    ring
  rw [h, Nat.sub_self]
  push_cast
  ring

lemma even_sum (m : ℕ) :
    (∑ k ∈ Finset.range (2 * m + 1), (-1 : ℤ) ^ (2 * m - k) * (k : ℤ)) = (m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := step (2 * m)
    have h2 := step (2 * m + 1)
    rw [ih] at h1
    rw [h1] at h2
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    refine h2.trans ?_
    push_cast
    ring

lemma sgn_sum (m : ℕ) : (∑ k ∈ Finset.range (2 * m + 1), (-1 : ℤ) ^ k) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_452677.main := by
  refine ⟨fun a => ?_, fun m => ⟨OMA_Helpers.even_sum m, ?_⟩,
    fun m => ⟨?_, OMA_Helpers.sgn_sum m⟩, ?_⟩
  · induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  · rw [OMA_Helpers.step (2 * m), OMA_Helpers.even_sum m]
    push_cast
    ring
  · rw [Finset.sum_range_succ, OMA_Helpers.sgn_sum m]
    simp [pow_succ, pow_mul]
  · intro d₁ d₂ x h1 h2 hx
    have hd : (d₁ * d₂) % 4 = 0 ∨ (d₁ * d₂) % 4 = 1 := by
      rcases h1 with h | h <;> rcases h2 with h' | h' <;> simp [Int.mul_emod, h, h']
    rcases Int.even_or_odd' x with ⟨y, rfl | rfl⟩
    · have : (2 * y) ^ 2 = 4 * y ^ 2 := by ring
      omega
    · have : (2 * y + 1) ^ 2 = 4 * (y ^ 2 + y) + 1 := by ring
      omega
