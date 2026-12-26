import OMAReductions.R_Erdos393_erdos_393_R1_H2_R1

/-!
Split H1 at d = 300.
-/

namespace OMA.R_Erdos393_erdos_393_R1_H2_R1_H1_R1

open scoped Nat
open UniqueFactorizationMonoid (radical)

def H1 : Prop :=
  ∀ d e : ℕ, d ≤ 300 → 0 < d → d < e → ∃ k : ℕ, ∀ b : ℕ, 0 < b →
    b + e ≤ (radical (b * (b + d) * (b + e))) ^ k

def H2 : Prop :=
  ∀ d e : ℕ, 300 < d → 0 < d → d < e → ∃ k : ℕ, ∀ b : ℕ, 0 < b →
    b + e ≤ (radical (b * (b + d) * (b + e))) ^ k

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_R1_H2_R1.H1 := by
  intro h1 h2 d e
  by_cases hle : d ≤ 300
  · exact h1 d e hle
  · exact h2 d e (by omega)

end OMA.R_Erdos393_erdos_393_R1_H2_R1_H1_R1
