import OMAReductions.R_Erdos864_erdos_864_R3_H1_R1

/-!
Split H3 interval 1 ≤ m at m = 301.
-/

namespace OMA.R_Erdos864_erdos_864_R3_H1_R1_H3_R1

open Finset
open scoped Pointwise

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 301 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ B : Finset ℕ, B ⊆ Icc 1 (N-1) →
    (∀ x ∈ B, ∀ y ∈ B, x % 2 = y % 2) →
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ u ∈ B,
      x ≤ y → z ≤ u → x+y = z+u → (x,y) = (z,u)) →
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ u ∈ B, x+y+z ≠ u) →
    (∀ u v : ℕ, v ≤ N → N ≤ 3*(v-u) → ∃ x ∈ B, x ∈ Ico u v) →
    3*m^2*B.card^2 ≤ (m+1)^2*N

def H2 : Prop :=
  ∀ m : ℕ, 301 < m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ B : Finset ℕ, B ⊆ Icc 1 (N-1) →
    (∀ x ∈ B, ∀ y ∈ B, x % 2 = y % 2) →
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ u ∈ B,
      x ≤ y → z ≤ u → x+y = z+u → (x,y) = (z,u)) →
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ u ∈ B, x+y+z ≠ u) →
    (∀ u v : ℕ, v ≤ N → N ≤ 3*(v-u) → ∃ x ∈ B, x ∈ Ico u v) →
    3*m^2*B.card^2 ≤ (m+1)^2*N

theorem main : H1 → H2 → OMA.R_Erdos864_erdos_864_R3_H1_R1.H3 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 301
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_Erdos864_erdos_864_R3_H1_R1_H3_R1
