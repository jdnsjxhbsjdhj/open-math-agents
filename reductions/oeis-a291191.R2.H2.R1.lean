import OMAReductions.R_oeis_a291191_R2

namespace OMA.R_oeis_a291191_R2_H2_R1

open OMA.S_oeis_a291191

/-- Exact evaluation of Sun's part (i) across `1 ≤ n ≤ 3` (`a 1 = 1, a 2 = 1, a 3 = 1`). -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → n ≤ 3 → 0 < a n) ∧
  (∀ n : ℕ, 0 < n → n ≤ 3 →
    (a n = 1 ↔ n ∈ ({1, 2, 3, 6, 7, 11, 12, 16, 19, 20, 23, 26, 63, 75, 98} : Finset ℕ)))

/-- Remaining indices `3 < n`. -/
def H2 : Prop :=
  (∀ n : ℕ, 3 < n → 0 < a n) ∧
  (∀ n : ℕ, 3 < n →
    (a n = 1 ↔ n ∈ ({1, 2, 3, 6, 7, 11, 12, 16, 19, 20, 23, 26, 63, 75, 98} : Finset ℕ)))

theorem main : H1 → H2 → OMA.R_oeis_a291191_R2.H2 := by
  intro h1 h2
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · by_cases hle : n ≤ 3
    · exact h1.1 n hn hle
    · exact h2.1 n (by omega)
  · by_cases hle : n ≤ 3
    · exact h1.2 n hn hle
    · exact h2.2 n (by omega)

end OMA.R_oeis_a291191_R2_H2_R1
