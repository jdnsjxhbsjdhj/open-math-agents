import OMAReductions.R_Green61_green_61_R2_H2_R1

/-!
Split H2 at B = 300.
-/

namespace OMA.R_Green61_green_61_R2_H2_R1_H2_R1

open Finset Filter
open scoped Pointwise Classical

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ K : ℕ, ∀ k ≥ K, ∀ S : Finset ℕ, ∀ f g : ℕ → ℕ × ℕ,
    S ⊆ Icc 1 (k^B) →
    (∀ i ∈ S, (f i).1 + (g i).1 = i^2) →
    (∀ b, #{i ∈ S | f i = b} ≤ k^2) →
    (∀ b, #{i ∈ S | g i = b} ≤ k^2) →
    (∀ u ∈ S, ∀ v ∈ S, u < v → f u = f v ∨ g u = g v →
      ∀ x ∈ S, v < x → ∀ y : ℕ, x^2 - y^2 ≠ v^2 - u^2) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, f a = f b → g b = g c →
      f c = f d → g d = g a → a ≠ b → b = c) →
    ∀ P : Finset (Finset ℕ), P.Nonempty → P.biUnion id = S →
    (↑P : Set (Finset ℕ)).Pairwise Disjoint →
    (∀ b ∈ P, #b = 6 ∧ ∃ i j l x y z : ℕ,
      b = {i,j,l,x,y,z} ∧ f i = f j ∧ g j = g l ∧ f l = f x ∧
      g x = g y ∧ f y = f z ∧ g z = g i) →
    (∀ c ∈ S.image f, k < #{b ∈ P | c ∈ b.image f}) →
    (∀ c ∈ S.image g, k < #{b ∈ P | c ∈ b.image g}) → False

set_option maxHeartbeats 1200000 in

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ K : ℕ, ∀ k ≥ K, ∀ S : Finset ℕ, ∀ f g : ℕ → ℕ × ℕ,
    S ⊆ Icc 1 (k^B) →
    (∀ i ∈ S, (f i).1 + (g i).1 = i^2) →
    (∀ b, #{i ∈ S | f i = b} ≤ k^2) →
    (∀ b, #{i ∈ S | g i = b} ≤ k^2) →
    (∀ u ∈ S, ∀ v ∈ S, u < v → f u = f v ∨ g u = g v →
      ∀ x ∈ S, v < x → ∀ y : ℕ, x^2 - y^2 ≠ v^2 - u^2) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, f a = f b → g b = g c →
      f c = f d → g d = g a → a ≠ b → b = c) →
    ∀ P : Finset (Finset ℕ), P.Nonempty → P.biUnion id = S →
    (↑P : Set (Finset ℕ)).Pairwise Disjoint →
    (∀ b ∈ P, #b = 6 ∧ ∃ i j l x y z : ℕ,
      b = {i,j,l,x,y,z} ∧ f i = f j ∧ g j = g l ∧ f l = f x ∧
      g x = g y ∧ f y = f z ∧ g z = g i) →
    (∀ c ∈ S.image f, k < #{b ∈ P | c ∈ b.image f}) →
    (∀ c ∈ S.image g, k < #{b ∈ P | c ∈ b.image g}) → False

set_option maxHeartbeats 1200000 in

theorem main : H1 → H2 → OMA.R_Green61_green_61_R2_H2_R1.H2 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_Green61_green_61_R2_H2_R1_H2_R1
