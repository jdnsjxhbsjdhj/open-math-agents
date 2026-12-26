import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1_H2_R1

/-!
Split H2 at a = 0.
-/

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ a : ℤ, a ≤ 0 → ¬ IsSquare a → 2 ≤ a.natAbs → ∀ r : ℕ, 1 ≤ r → ∃ B : ℕ,
    ∀ b : ℕ, B ≤ b →
      r * ((range b).filter (fun p => ∃ q : ℕ, q.Prime ∧ Nat.log 2 b < q ∧
        Nat.sqrt (((range b).filter Nat.Prime).card / r) < (p - 1) / q ∧ (p.Prime ∧ q ∣ p-1 ∧ (a : ZMod p) ^ ((p-1)/q) = 1))).card ≤ ((range b).filter Nat.Prime).card

def H2 : Prop :=
  ∀ a : ℤ, 0 < a → ¬ IsSquare a → 2 ≤ a.natAbs → ∀ r : ℕ, 1 ≤ r → ∃ B : ℕ,
    ∀ b : ℕ, B ≤ b →
      r * ((range b).filter (fun p => ∃ q : ℕ, q.Prime ∧ Nat.log 2 b < q ∧
        Nat.sqrt (((range b).filter Nat.Prime).card / r) < (p - 1) / q ∧ (p.Prime ∧ q ∣ p-1 ∧ (a : ZMod p) ^ ((p-1)/q) = 1))).card ≤ ((range b).filter Nat.Prime).card

theorem main : H1 → H2 → OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a
  by_cases hle : a ≤ 0
  · exact h1 a hle
  · exact h2 a (by omega)

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1_H2_R1_H2_R1
