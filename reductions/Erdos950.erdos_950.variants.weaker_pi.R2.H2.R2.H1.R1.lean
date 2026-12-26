import OMAReductions.R_Erdos950_erdos_950_variants_weaker_pi_R2_H2_R2

/-!
Split H1 interval 2 ≤ j at j = 302.
-/

namespace OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2_H2_R2_H1_R1

open Filter
open scoped Nat.Prime

def H1 : Prop :=
  ∀ j : ℕ, 2 ≤ j → j ≤ 302 → ∀ᶠ x : ℕ in atTop, x.Prime → (x - 2).Prime →
    (∀ k : ℕ, k ≤ 4 → k + 1 ≤ π x - π (x - Nat.nth Nat.Prime (k * j))) →
    ∃ y < x, j * π x < j * π y + π (x - y)

def H2 : Prop :=
  ∀ j : ℕ, 302 < j → ∀ᶠ x : ℕ in atTop, x.Prime → (x - 2).Prime →
    (∀ k : ℕ, k ≤ 4 → k + 1 ≤ π x - π (x - Nat.nth Nat.Prime (k * j))) →
    ∃ y < x, j * π x < j * π y + π (x - y)

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2_H2_R2.H1 := by
  intro h1 h2 j hlo
  by_cases hle : j ≤ 302
  · exact h1 j hlo hle
  · exact h2 j (by omega)

end OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2_H2_R2_H1_R1
