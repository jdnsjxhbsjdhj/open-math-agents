import OMAStatements.S_mo_75965
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_75965.main := by
  have halt : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) = 0 := by
    intro n hn
    have h := add_pow (-1 : ℤ) (1 : ℤ) n
    simp only [neg_add_cancel, zero_pow (by omega : n ≠ 0), one_pow, mul_one] at h
    exact h.symm
  exact ⟨fun g hg ↦ ⟨halt (2 * g) (by omega), halt g hg⟩, by decide,
    fun b dL hdL ↦ ⟨by linarith, fun hb ↦ by omega⟩⟩
