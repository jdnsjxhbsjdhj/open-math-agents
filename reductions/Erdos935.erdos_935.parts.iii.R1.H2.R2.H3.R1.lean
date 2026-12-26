import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R2

/-!
Split H3 at L = 300.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H3_R1

open Filter
open scoped Classical

def H1 : Prop :=
  ∀ L : ℕ, L ≤ 300 → ∃ C : ℕ, ∀ d u v : ℕ, 1 < d → Squarefree d →
    0 < v → u^2 = 1 + d*v^2 →
    (∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → u ≤ a) →
    (IsSquare u ∨ IsSquare (2*u^2-1)) →
    (∀ p : ℕ, p.Prime → p ∣ d → L < p → p ∣ v) → d ≤ C

def H2 : Prop :=
  ∀ L : ℕ, 300 < L → ∃ C : ℕ, ∀ d u v : ℕ, 1 < d → Squarefree d →
    0 < v → u^2 = 1 + d*v^2 →
    (∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → u ≤ a) →
    (IsSquare u ∨ IsSquare (2*u^2-1)) →
    (∀ p : ℕ, p.Prime → p ∣ d → L < p → p ∣ v) → d ≤ C

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2.H3 := by
  intro h1 h2 L
  by_cases hle : L ≤ 300
  · exact h1 L hle
  · exact h2 L (by omega)

end OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H3_R1
