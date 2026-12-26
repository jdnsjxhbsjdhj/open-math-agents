import OMAReductions.R_oeis_a204137_R1_H4_R1

/-!
Split H1 interval 0 < m at m = 300.
-/

namespace OMA.R_oeis_a204137_R1_H4_R1_H1_R1

open OMA.S_oeis_a204137 (T Valid row rowList tab)

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → ¬ m.Prime → Odd m → (∀ r : ℕ, 0 < r → T r 0 ≠ m) →
    ∀ threshold : ℕ, ∃ n p : ℕ, threshold ≤ n ∧ 0 < n ∧ p.Prime ∧
      Valid (rowList n ++ [p]) ∧
      tab (fun i => (rowList n ++ [p]).getD i 0) n 0 = m

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ¬ m.Prime → Odd m → (∀ r : ℕ, 0 < r → T r 0 ≠ m) →
    ∀ threshold : ℕ, ∃ n p : ℕ, threshold ≤ n ∧ 0 < n ∧ p.Prime ∧
      Valid (rowList n ++ [p]) ∧
      tab (fun i => (rowList n ++ [p]).getD i 0) n 0 = m

theorem main : H1 → H2 → OMA.R_oeis_a204137_R1_H4_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 300
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a204137_R1_H4_R1_H1_R1
