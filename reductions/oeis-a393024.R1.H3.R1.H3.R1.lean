import OMAReductions.R_oeis_a393024_R1_H3_R1

/-!
Split H3 at q = 300.
-/

namespace OMA.R_oeis_a393024_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ q r : ℕ, q ≤ 300 → 9882673 < q → r ≤ 2 * q →
    ∃ h : ℕ, h ≤ 32 ∧ (∃ (u : Fin 2) (l : List (ℕ × ℕ)),
      (∀ p ∈ l, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
      l.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2) ∧
      u.val + (l.map (fun p => p.1 ^ p.2)).sum = r + h * (2 * q - h))

def H2 : Prop :=
  ∀ q r : ℕ, 300 < q → 9882673 < q → r ≤ 2 * q →
    ∃ h : ℕ, h ≤ 32 ∧ (∃ (u : Fin 2) (l : List (ℕ × ℕ)),
      (∀ p ∈ l, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
      l.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2) ∧
      u.val + (l.map (fun p => p.1 ^ p.2)).sum = r + h * (2 * q - h))

theorem main : H1 → H2 → OMA.R_oeis_a393024_R1_H3_R1.H3 := by
  intro h1 h2 q r
  by_cases hle : q ≤ 300
  · exact h1 q r hle
  · exact h2 q r (by omega)

end OMA.R_oeis_a393024_R1_H3_R1_H3_R1
