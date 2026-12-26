import OMAReductions.R_oeis_a280074_R1

/-!
Split H1 interval 1 ≤ m at m = 3907426682102025860342.
-/

namespace OMA.R_oeis_a280074_R1_H1_R1

open OMA.S_oeis_a280074
open ArithmeticFunction in

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 3907426682102025860342 → m ≤ 7814853364204051720684 → ¬ ∀ i < 8,
    (∃ p, (m + i).factorization p = 2) ∧ (∃ q, 3 ≤ (m + i).factorization q)

def H2 : Prop :=
  ∀ m : ℕ, 3907426682102025860342 < m → m ≤ 7814853364204051720684 → ¬ ∀ i < 8,
    (∃ p, (m + i).factorization p = 2) ∧ (∃ q, 3 ≤ (m + i).factorization q)

theorem main : H1 → H2 → OMA.R_oeis_a280074_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 3907426682102025860342
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a280074_R1_H1_R1
