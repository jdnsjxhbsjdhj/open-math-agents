import OMAReductions.R_oeis_a342172_R1

namespace OMA.R_oeis_a342172_R1_H2_R1

open OMA.S_oeis_a342172

/-- Uniqueness of the modal squarefree prime-factor count across octaves `5 ≤ n ≤ 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 → ∃ k < n, ∀ l < n, l ≠ k →
    count n (Multiset.replicate l 1) < count n (Multiset.replicate k 1)

/-- Remaining octaves `8 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∃ k < n, ∀ l < n, l ≠ k →
    count n (Multiset.replicate l 1) < count n (Multiset.replicate k 1)

theorem main : H1 → H2 → OMA.R_oeis_a342172_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 7
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a342172_R1_H2_R1
