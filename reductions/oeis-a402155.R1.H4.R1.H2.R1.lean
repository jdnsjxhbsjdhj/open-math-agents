import OMAReductions.R_oeis_a402155_R1_H4_R1

/-!
Split H2 at m = 0.
-/

namespace OMA.R_oeis_a402155_R1_H4_R1_H2_R1

open OMA.S_oeis_a402155

def H1 : Prop :=
  ∀ m : ℤ, m ≤ 0 → m ≠ 0 → ∃ B : ℝ, ∀ N : ℕ, |(c N m : ℝ) - N * q m| ≤ B

def H2 : Prop :=
  ∀ m : ℤ, 0 < m → m ≠ 0 → ∃ B : ℝ, ∀ N : ℕ, |(c N m : ℝ) - N * q m| ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a402155_R1_H4_R1.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 0
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a402155_R1_H4_R1_H2_R1
