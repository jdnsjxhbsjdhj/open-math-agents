import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R2_H2_R1

/-!
Split H1 at w = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R2_H2_R1_H1_R1

open Finset
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ w : ℕ, w ≤ 300 → ∃ e D : ℕ, 0 < D ∧ ∀ B : ℕ, ∃ X ≥ B,
    X < (D * (Nat.log 2 (X + 2)) ^ e) *
      ((range X).filter (fun a => 0 < a ∧ ∀ i : ℕ, i < w →
        ∀ p : ℕ, p.Prime → 2 < p → p ∣ a + i →
          (a + i) / p < p → p ≤ 2 * ((a + i) / p))).card

def H2 : Prop :=
  ∀ w : ℕ, 300 < w → ∃ e D : ℕ, 0 < D ∧ ∀ B : ℕ, ∃ X ≥ B,
    X < (D * (Nat.log 2 (X + 2)) ^ e) *
      ((range X).filter (fun a => 0 < a ∧ ∀ i : ℕ, i < w →
        ∀ p : ℕ, p.Prime → 2 < p → p ∣ a + i →
          (a + i) / p < p → p ≤ 2 * ((a + i) / p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R2_H2_R1.H1 := by
  intro h1 h2 w
  by_cases hle : w ≤ 300
  · exact h1 w hle
  · exact h2 w (by omega)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R2_H2_R1_H1_R1
