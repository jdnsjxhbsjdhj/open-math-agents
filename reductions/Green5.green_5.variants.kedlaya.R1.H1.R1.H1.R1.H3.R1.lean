import OMAReductions.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1
import Mathlib

/-!
# Odd order: uniqueness and the field configuration

The existence of the field configuration in a minimal simple group `S` of odd order that satisfies
the transitivity theorem is cut at the uniqueness theorem (Bender and Glauberman, *Local Analysis
for the Odd Order Theorem*, Theorem 9.6).

* `H1`: the uniqueness theorem, from the transitivity theorem. An elementary abelian subgroup of
  order at least `q ^ 2` that commutes with an elementary abelian subgroup of order at least
  `p ^ 3` is in exactly one maximal subgroup.
* `H2`: the field configuration, from the uniqueness theorem. This is Chapters III and IV of the
  local analysis, and the character theory. It is deep.

Both statements are theorems of the Lean library https://github.com/yawara/odd-order (Yawara
Ishida, Apache License 2.0) or follow from it. The library is larger than the size limit of this
repository.

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1

/-- **Uniqueness theorem** in a minimal simple group of odd order that satisfies the conclusion of
the transitivity theorem. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) → (∃ a b : S, a * b ≠ b * a) →
  (∀ (p q : ℕ) (P : Sylow p S) (A E Q R : Subgroup S), p.Prime → q.Prime → q ≠ p →
    A ≤ P → P ≤ normalizer (A : Set S) → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
    (P : Subgroup S) ⊓ centralizer (A : Set S) ≤ A →
    E ≤ A → (∀ e ∈ E, e ^ p = 1) → p ^ 3 ≤ Nat.card E →
    (IsPGroup q Q ∧ A ≤ normalizer (Q : Set S) ∧
      ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → Q ≤ T → T = Q) →
    (IsPGroup q R ∧ A ≤ normalizer (R : Set S) ∧
      ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → R ≤ T → T = R) →
    ∃ K : Subgroup S, K ≤ centralizer (A : Set S) ∧
      centralizer (A : Set S) ≤ normalizer (K : Set S) ∧ ¬ p ∣ Nat.card K ∧
      ∃ k ∈ K, ∀ x, x ∈ R ↔ k⁻¹ * x * k ∈ Q) →
  ∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
    A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M

/-- **The field configuration exists**, in a minimal simple group of odd order that satisfies the
conclusion of the uniqueness theorem. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) →
  (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
    A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M) →
  ∃ (p q : ℕ) (_ : Fact p.Prime), q.Prime ∧ q < p ∧
    ((p ^ q - 1) / (p - 1)).Coprime (p - 1) ∧
    ∃ (α : Multiplicative (GaloisField p q) →* S)
      (β : (Units.map (Algebra.norm (ZMod p) (S := GaloisField p q))).ker →* S)
      (Q : Subgroup S) (y : S), Function.Injective α ∧ Function.Injective β ∧
      (∀ u x, β u * α (Multiplicative.ofAdd x) * (β u)⁻¹ =
        α (Multiplicative.ofAdd ((u : (GaloisField p q)ˣ) * x))) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a) ∧ ¬ p ∣ Nat.card Q ∧ y ∈ Q ∧
      (∀ c : ZMod p, α (Multiplicative.ofAdd (algebraMap _ _ c)) ∈ normalizer (Q : Set S)) ∧
      ∀ c : ZMod p, y * α (Multiplicative.ofAdd (algebraMap _ _ c)) * y⁻¹ ∈
        normalizer (β.range : Set S)

theorem main : H1 → H2 → OMA.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 S _ _ _ hodd hsol hloc hx ht
  have hnc : ∃ a b : S, a * b ≠ b * a := by
    by_contra h
    push Not at h
    obtain ⟨x, -, hx⟩ := hx
    let _ : CommGroup (centralizer {x}) :=
      { (inferInstance : Group (centralizer {x})) with mul_comm := fun a b => Subtype.ext (h a b) }
    exact hx CommGroup.isNilpotent
  exact h2 S hodd hsol hloc hx (h1 S hodd hsol hnc ht)

end OMA.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1
