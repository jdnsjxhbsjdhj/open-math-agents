import OMAReductions.R_oeis_a280074_R1

/-!
Split tail 7814853364204051720685 ≤ m at m = 7814853364204051721685.
-/

namespace OMA.R_oeis_a280074_R1_H2_R1

open OMA.S_oeis_a280074
open ArithmeticFunction in

def H1 : Prop :=
  ∀ m : ℕ, 7814853364204051720685 ≤ m → m ≤ 7814853364204051721685 → m ≤ 15629706728408103441368 → ¬ ∀ i < 8,
    (∃ p, (m + i).factorization p = 2) ∧ (∃ q, 3 ≤ (m + i).factorization q)

def H2 : Prop :=
  ∀ m : ℕ, 7814853364204051721685 < m → m ≤ 15629706728408103441368 → ¬ ∀ i < 8,
    (∃ p, (m + i).factorization p = 2) ∧ (∃ q, 3 ≤ (m + i).factorization q)

theorem main : H1 → H2 → OMA.R_oeis_a280074_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 7814853364204051721685
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a280074_R1_H2_R1
