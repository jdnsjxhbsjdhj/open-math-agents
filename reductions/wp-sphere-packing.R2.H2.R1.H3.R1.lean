import OMAReductions.R_wp_sphere_packing_R2_H2_R1

/-!
Split H3 at Q = 300.
-/

namespace OMA.R_wp_sphere_packing_R2_H2_R1_H3_R1

open MeasureTheory Metric Filter OMA.S_wp_sphere_packing
open scoped Classical

def H1 : Prop :=
  ∀ Q : ℕ, Q ≤ 300 → ∃ q : ℕ, Q ≤ q ∧
    ∀ F U : Finset (Fin 6 → ℤ), F.Nonempty →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → (2 * (q : ℤ))^2 ≤ ∑ i, (x i - y i)^2) →
    (∀ z, z ∈ U ↔ ∃ x ∈ F, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
    (∀ A : Finset (Fin 6 → ℤ), A ⊂ F → A.Nonempty →
      ∀ V : Finset (Fin 6 → ℤ),
        (∀ z, z ∈ V ↔ ∃ x ∈ A, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
        (U.card - V.card)^2 < 192 * (q^6 * (F.card - A.card))^2) →
    192 * (q^6 * F.card)^2 ≤ U.card^2

def H2 : Prop :=
  ∀ Q : ℕ, 300 < Q → ∃ q : ℕ, Q ≤ q ∧
    ∀ F U : Finset (Fin 6 → ℤ), F.Nonempty →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → (2 * (q : ℤ))^2 ≤ ∑ i, (x i - y i)^2) →
    (∀ z, z ∈ U ↔ ∃ x ∈ F, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
    (∀ A : Finset (Fin 6 → ℤ), A ⊂ F → A.Nonempty →
      ∀ V : Finset (Fin 6 → ℤ),
        (∀ z, z ∈ V ↔ ∃ x ∈ A, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
        (U.card - V.card)^2 < 192 * (q^6 * (F.card - A.card))^2) →
    192 * (q^6 * F.card)^2 ≤ U.card^2

theorem main : H1 → H2 → OMA.R_wp_sphere_packing_R2_H2_R1.H3 := by
  intro h1 h2 Q
  by_cases hle : Q ≤ 300
  · exact h1 Q hle
  · exact h2 Q (by omega)

end OMA.R_wp_sphere_packing_R2_H2_R1_H3_R1
