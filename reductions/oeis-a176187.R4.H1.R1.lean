import OMAReductions.R_oeis_a176187_R4

/-!
Split H1 at n₀ = 300.
-/

namespace OMA.R_oeis_a176187_R4_H1_R1

open OMA.S_oeis_a176187 hiding main

def H1 : Prop :=
  ∀ n₀ : ℕ, n₀ ≤ 300 → ∃ B : ℕ, ∀ m : ℕ, (2 * f^[m] n₀ + 1).Prime → f (f^[m] n₀) ≤ B

def H2 : Prop :=
  ∀ n₀ : ℕ, 300 < n₀ → ∃ B : ℕ, ∀ m : ℕ, (2 * f^[m] n₀ + 1).Prime → f (f^[m] n₀) ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a176187_R4.H1 := by
  intro h1 h2 n₀
  by_cases hle : n₀ ≤ 300
  · exact h1 n₀ hle
  · exact h2 n₀ (by omega)

end OMA.R_oeis_a176187_R4_H1_R1
