import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1_H2_R1

/-!
Split H1 at a = 0.
-/

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ a : ℤ, a ≤ 0 → ¬ IsSquare a → 2 ≤ a.natAbs → ∃ C B : ℕ, 0 < C ∧
    ∀ b : ℕ, B ≤ b → ∀ q : ℕ, q.Prime → q ≤ Nat.log 2 b →
      (q - 1) * q * ((range b).filter (fun p => (p.Prime ∧ q ∣ p-1 ∧ (a : ZMod p) ^ ((p-1)/q) = 1))).card ≤ C * ((range b).filter Nat.Prime).card

def H2 : Prop :=
  ∀ a : ℤ, 0 < a → ¬ IsSquare a → 2 ≤ a.natAbs → ∃ C B : ℕ, 0 < C ∧
    ∀ b : ℕ, B ≤ b → ∀ q : ℕ, q.Prime → q ≤ Nat.log 2 b →
      (q - 1) * q * ((range b).filter (fun p => (p.Prime ∧ q ∣ p-1 ∧ (a : ZMod p) ^ ((p-1)/q) = 1))).card ≤ C * ((range b).filter Nat.Prime).card

theorem main : H1 → H2 → OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 a
  by_cases hle : a ≤ 0
  · exact h1 a hle
  · exact h2 a (by omega)

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1_H2_R1_H1_R1
