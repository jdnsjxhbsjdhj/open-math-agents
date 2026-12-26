import OMAReductions.R_Erdos52_erdos_52_R3_H1_R1_H2_R1_H2_R1

/-!
Split tail 3 ≤ m at m = 303.
-/

namespace OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Pointwise

def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → m ≤ 303 → ∃ D : ℕ, 1 ≤ D ∧ ∀ A : Finset ℕ,
    (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    (A + A).card ^ 2 ≤ A.card ^ 3 →
    A.card ^ 5 ≤ addEnergy A A ^ 2 →
    A.card ^ 2 < 8 * ((A ×ˢ A).filter (fun p =>
      A.card < ((A ×ˢ A).filter (fun q => q.1 * q.2 = p.1 * p.2)).card ^ m)).card →
    (A + A).card < (A * A).card →
    A.card ^ (2 * m - 1) ≤ (D * (A * A).card) ^ m

/-- A dense family of elements in light fibres of a map with few values. -/

def H2 : Prop :=
  ∀ m : ℕ, 303 < m → ∃ D : ℕ, 1 ≤ D ∧ ∀ A : Finset ℕ,
    (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    (A + A).card ^ 2 ≤ A.card ^ 3 →
    A.card ^ 5 ≤ addEnergy A A ^ 2 →
    A.card ^ 2 < 8 * ((A ×ˢ A).filter (fun p =>
      A.card < ((A ×ˢ A).filter (fun q => q.1 * q.2 = p.1 * p.2)).card ^ m)).card →
    (A + A).card < (A * A).card →
    A.card ^ (2 * m - 1) ≤ (D * (A * A).card) ^ m

/-- A dense family of elements in light fibres of a map with few values. -/

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 303
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1_H2_R1_H2_R1
