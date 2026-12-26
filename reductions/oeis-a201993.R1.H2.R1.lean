import OMAReductions.R_oeis_a201993_R1

/-!
Split tail 28 ≤ n at n = 100.
-/

namespace OMA.R_oeis_a201993_R1_H2_R1

open OMA.S_oeis_a201993

def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → n ≤ 100 → ∃ c : Fin ⌈rho*(n:ℝ)*(n-2) + n/2 + 1⌉₊ → EuclideanSpace ℝ (Fin 2), (∀ i, ‖c i‖ ≤ (n:ℝ)-1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j))

def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ c : Fin ⌈rho*(n:ℝ)*(n-2) + n/2 + 1⌉₊ → EuclideanSpace ℝ (Fin 2), (∀ i, ‖c i‖ ≤ (n:ℝ)-1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j))

theorem main : H1 → H2 → OMA.R_oeis_a201993_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 100
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a201993_R1_H2_R1
