import OMAReductions.R_oeis_a094709_R1_H2_R1

/-!
Split tail 6 < n at n = 306.
-/

namespace OMA.R_oeis_a094709_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 306 → ∃ k : ℕ, k < OMA.S_oeis_a094709.primorial n ∧ (OMA.S_oeis_a094709.primorial n - k).Prime ∧ (OMA.S_oeis_a094709.primorial n + k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 306 < n → ∃ k : ℕ, k < OMA.S_oeis_a094709.primorial n ∧ (OMA.S_oeis_a094709.primorial n - k).Prime ∧ (OMA.S_oeis_a094709.primorial n + k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a094709_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 306
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a094709_R1_H2_R1_H2_R1
