import OMAReductions.R_OeisA228624_conjecture_2_R1

/-!
Split H1 interval 176 < n at n = 476.
-/

namespace OMA.R_OeisA228624_conjecture_2_R1_H1_R1

open Matrix

def H1 : Prop :=
  ∀ n : ℕ, 176 < n → n ≤ 476 → ∃ k ≤ n, n - k ≤ 2 * n.log2 ∧
    Matrix.det (fun i j : Fin k => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 476 < n → ∃ k ≤ n, n - k ≤ 2 * n.log2 ∧
    Matrix.det (fun i j : Fin k => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA228624_conjecture_2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 476
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA228624_conjecture_2_R1_H1_R1
