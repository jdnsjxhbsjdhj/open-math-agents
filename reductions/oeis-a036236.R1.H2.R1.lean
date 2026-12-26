import OMAReductions.R_oeis_a036236_R1

namespace OMA.R_oeis_a036236_R1_H2_R1

/-- For `k > n`, divisibility `k ∣ 2^k - n` yields `0 < k` and `2^k % k = n`. -/
def H1 : Prop :=
  ∀ n k : ℕ, n < k → k ∣ 2 ^ k - n → 0 < k ∧ 2 ^ k % k = n

/-- Unbounded divisibility formulation `k ∣ 2^k - n` for non-powers of two. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → (¬ ∃ j : ℕ, n = 2 ^ j) →
    ∀ B : ℕ, ∃ k : ℕ, max B n < k ∧ k ∣ 2 ^ k - n

theorem main : H1 → H2 → OMA.R_oeis_a036236_R1.H2 := by
  intro h1 h2 n hn hnpow
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨k, hgt, hdvd⟩ := h2 n hn hnpow B
  exact ⟨k, h1 n k (lt_of_le_of_lt (le_max_right B n) hgt) hdvd,
    lt_of_le_of_lt (le_max_left B n) hgt⟩

end OMA.R_oeis_a036236_R1_H2_R1
