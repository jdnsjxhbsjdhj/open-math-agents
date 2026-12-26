import OMAReductions.R_oeis_a046747_R1_H2_R1_H2_R1

/-!
Split tail 1 ≤ m at m = 301.
-/

namespace OMA.R_oeis_a046747_R1_H2_R1_H2_R1_H2_R1

open Finset Filter OMA.S_oeis_a046747
open scoped Classical

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 301 → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    let Row := Fin (n+1) → Bool
    let embed (r : Row) : Fin (n+1) → ℝ := fun j => if r j then 1 else 0
    let independent := univ.filter fun B : Fin n → Row =>
      LinearIndependent ℝ (fun i => embed (B i))
    let hits (B : Fin n → Row) := univ.filter fun y : Row =>
      y ≠ (fun _ => false) ∧ (∀ i, y ≠ B i) ∧
      embed y ∈ Submodule.span ℝ (Set.range (fun i => embed (B i))) ∧
      (∀ j, (∀ i, B i j = false) → y j = true) ∧
      ∀ j k, j ≠ k → (∀ i, B i j = B i k) → y j ≠ y k
    m * (∑ B ∈ independent, (hits B).card) ≤ (n + 2) * (n + 1) * 2 ^ ((n + 1) * n)

def H2 : Prop :=
  ∀ m : ℕ, 301 < m → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    let Row := Fin (n+1) → Bool
    let embed (r : Row) : Fin (n+1) → ℝ := fun j => if r j then 1 else 0
    let independent := univ.filter fun B : Fin n → Row =>
      LinearIndependent ℝ (fun i => embed (B i))
    let hits (B : Fin n → Row) := univ.filter fun y : Row =>
      y ≠ (fun _ => false) ∧ (∀ i, y ≠ B i) ∧
      embed y ∈ Submodule.span ℝ (Set.range (fun i => embed (B i))) ∧
      (∀ j, (∀ i, B i j = false) → y j = true) ∧
      ∀ j k, j ≠ k → (∀ i, B i j = B i k) → y j ≠ y k
    m * (∑ B ∈ independent, (hits B).card) ≤ (n + 2) * (n + 1) * 2 ^ ((n + 1) * n)

theorem main : H1 → H2 → OMA.R_oeis_a046747_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 301
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a046747_R1_H2_R1_H2_R1_H2_R1
