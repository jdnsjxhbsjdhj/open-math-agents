import OMAReductions.R_Erdos138_erdos_138_variants_quotient_R2

/-!
Split H1 at B = 300.
-/

namespace OMA.R_Erdos138_erdos_138_variants_quotient_R2_H1_R1

open Erdos138 Filter

def H1 : Prop :=
  ∀ B C : ℕ, B ≤ 300 → 0 < B → ∀ᶠ k : ℕ in atTop, C * B ^ k < W k

def H2 : Prop :=
  ∀ B C : ℕ, 300 < B → 0 < B → ∀ᶠ k : ℕ in atTop, C * B ^ k < W k

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_quotient_R2.H1 := by
  intro h1 h2 B C
  by_cases hle : B ≤ 300
  · exact h1 B C hle
  · exact h2 B C (by omega)

end OMA.R_Erdos138_erdos_138_variants_quotient_R2_H1_R1
