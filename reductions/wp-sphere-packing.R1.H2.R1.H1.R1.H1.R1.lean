import OMAReductions.R_wp_sphere_packing_R1_H2_R1_H1_R1

/-!
Split H1 interval 0 < s at s = 300.
-/

namespace OMA.R_wp_sphere_packing_R1_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ s : ℕ, 0 < s → s ≤ 300 → ∃ B : ℕ, ∀ (L : ℕ) (P : Finset (Fin 4 → ℤ)),
    (∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ L) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → (s : ℤ) ≤ ∑ i, (x i - y i)^2) →
    P.card * s^2 ≤ 2 * (L+B)^4

def H2 : Prop :=
  ∀ s : ℕ, 300 < s → ∃ B : ℕ, ∀ (L : ℕ) (P : Finset (Fin 4 → ℤ)),
    (∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ L) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → (s : ℤ) ≤ ∑ i, (x i - y i)^2) →
    P.card * s^2 ≤ 2 * (L+B)^4

theorem main : H1 → H2 → OMA.R_wp_sphere_packing_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 s hlo
  by_cases hle : s ≤ 300
  · exact h1 s hlo hle
  · exact h2 s (by omega)

end OMA.R_wp_sphere_packing_R1_H2_R1_H1_R1_H1_R1
