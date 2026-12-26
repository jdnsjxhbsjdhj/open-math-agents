import OMAReductions.R_OeisA189409_conjecture_2_R1_H2_R1

/-!
Split H1 at B = 300.
-/

namespace OMA.R_OeisA189409_conjecture_2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ n : ℕ, B < n ∧
    ∀ x : ZMod (OeisA189409.a n), x ^ (OeisA189409.a n) = x

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ n : ℕ, B < n ∧
    ∀ x : ZMod (OeisA189409.a n), x ^ (OeisA189409.a n) = x

theorem main : H1 → H2 → OMA.R_OeisA189409_conjecture_2_R1_H2_R1.H1 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_OeisA189409_conjecture_2_R1_H2_R1_H1_R1
