import OMAReductions.R_oeis_a113918_R1

/-!
Split tail 2 ≤ b at b = 302.
-/

namespace OMA.R_oeis_a113918_R1_H2_R1

open OMA.S_oeis_a113918

def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b → b ≤ 302 → ∃ B : ℕ, ∀ x ∈ Reach b, 0 ∈ b.digits (x^2) →
    ∀ y : ℕ, isChunk b x y → y ≤ B

def H2 : Prop :=
  ∀ b : ℕ, 302 < b → ∃ B : ℕ, ∀ x ∈ Reach b, 0 ∈ b.digits (x^2) →
    ∀ y : ℕ, isChunk b x y → y ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a113918_R1.H2 := by
  intro h1 h2 b hlo
  by_cases hle : b ≤ 302
  · exact h1 b hlo hle
  · exact h2 b (by omega)

end OMA.R_oeis_a113918_R1_H2_R1
