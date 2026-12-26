import OMAReductions.R_oeis_a055174_R1_H2_R1

/-!
Split H3 interval 188 < m at m = 488.
-/

namespace OMA.R_oeis_a055174_R1_H2_R1_H3_R1

open OMA.S_oeis_a055174
open Finset

def H1 : Prop :=
  ∀ m : ℕ, 188 < m → m ≤ 488 → (∃ K : ℕ, ∀ j : ℕ, 0 < j → j < m → j ∈ stage K) →
    ∃ n x : ℕ, 2 < (stage n).count x ∧
      ∀ j : ℕ, j < n+m → ∀ y : ℕ, (stage j).count y = (stage n).count x → y = x

def H2 : Prop :=
  ∀ m : ℕ, 488 < m → (∃ K : ℕ, ∀ j : ℕ, 0 < j → j < m → j ∈ stage K) →
    ∃ n x : ℕ, 2 < (stage n).count x ∧
      ∀ j : ℕ, j < n+m → ∀ y : ℕ, (stage j).count y = (stage n).count x → y = x

theorem main : H1 → H2 → OMA.R_oeis_a055174_R1_H2_R1.H3 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 488
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a055174_R1_H2_R1_H3_R1
