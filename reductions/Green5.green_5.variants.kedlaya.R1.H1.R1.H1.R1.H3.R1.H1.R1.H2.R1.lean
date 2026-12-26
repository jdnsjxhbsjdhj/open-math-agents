import OMAReductions.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-!
# Uniqueness inside the Fitting subgroup: two cases

This is Theorem 8.1 of Bender and Glauberman, *Local Analysis for the Odd Order Theorem*. `H1` is the
case where the Fitting subgroup of the maximal subgroup `M` is a `p`-group. `H2` is the other case.

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

/-- **Theorem 8.1, first case.** Each normal nilpotent subgroup of `M` is a `p`-group. -/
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
  ∀ (M N : Subgroup S) (p : ℕ) (E : Subgroup S), IsCoatom M → N ≤ M →
    M ≤ normalizer (N : Set S) → Group.IsNilpotent N → p.Prime → E ≤ N →
    (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E →
    (∀ F : Subgroup S, F ≤ M → M ≤ normalizer (F : Set S) → Group.IsNilpotent F →
      IsPGroup p F) →
    ∃ U F : Subgroup S, U ≤ F ∧ F ≤ M ∧ M ≤ normalizer (F : Set S) ∧ Group.IsNilpotent F ∧
      ∃! L : Subgroup S, IsCoatom L ∧ U ≤ L

/-- **Theorem 8.1, second case.** Some normal nilpotent subgroup of `M` is not a `p`-group. -/
def H2 : Prop :=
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
  ∀ (M N : Subgroup S) (p : ℕ) (E : Subgroup S), IsCoatom M → N ≤ M →
    M ≤ normalizer (N : Set S) → Group.IsNilpotent N → p.Prime → E ≤ N →
    (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E →
    (∃ F : Subgroup S, F ≤ M ∧ M ≤ normalizer (F : Set S) ∧ Group.IsNilpotent F ∧
      ¬ IsPGroup p F) →
    ∃ U F : Subgroup S, U ≤ F ∧ F ≤ M ∧ M ≤ normalizer (F : Set S) ∧ Group.IsNilpotent F ∧
      ∃! L : Subgroup S, IsCoatom L ∧ U ≤ L

theorem main : H1 → H2 → OMA.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 S _ _ _ hodd hsol hnc ht M N p E a1 a2 a3 a4 a5 a6 a7 a8 a9
  by_cases h : ∀ F : Subgroup S, F ≤ M → M ≤ normalizer (F : Set S) → Group.IsNilpotent F →
      IsPGroup p F
  · exact h1 S hodd hsol hnc ht M N p E a1 a2 a3 a4 a5 a6 a7 a8 a9 h
  · push Not at h
    exact h2 S hodd hsol hnc ht M N p E a1 a2 a3 a4 a5 a6 a7 a8 a9 h

end OMA.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
