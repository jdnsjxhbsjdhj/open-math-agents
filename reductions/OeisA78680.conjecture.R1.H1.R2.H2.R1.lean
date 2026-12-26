import OMAReductions.R_OeisA78680_conjecture_R1_H1_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_OeisA78680_conjecture_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → k = 20 ∨ k = 24 →
    (3 : ZMod (Nat.fermatNumber k)) ^ ((Nat.fermatNumber k - 1) / 2) ≠ -1

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k = 20 ∨ k = 24 →
    (3 : ZMod (Nat.fermatNumber k)) ^ ((Nat.fermatNumber k - 1) / 2) ≠ -1

theorem main : H1 → H2 → OMA.R_OeisA78680_conjecture_R1_H1_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_OeisA78680_conjecture_R1_H1_R2_H2_R1
