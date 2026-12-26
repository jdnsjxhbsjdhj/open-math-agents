import OMAReductions.R_oeis_a392329_R2

/-!
Split H1 interval 0 < n at n = 300.
-/

namespace OMA.R_oeis_a392329_R2_H1_R1

open OMA.S_oeis_a392329

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a392329_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a392329_R2_H1_R1
