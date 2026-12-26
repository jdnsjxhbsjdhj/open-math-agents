import OMAReductions.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The Section 8 case split and the Section 9 statement are reused from the reduction of mo-209953.

namespace OMA.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1

open Subgroup

/-- Bender and Glauberman, Theorem 8.1, when all normal nilpotent subgroups are p-groups. -/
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
    ∃ U F D : Subgroup S, U ≤ F ∧ F ≤ M ∧ M ≤ normalizer (F : Set S) ∧ Group.IsNilpotent F ∧
      (∃! L : Subgroup S, IsCoatom L ∧ U ≤ L) ∧ (∀ a ∈ D, ∀ b ∈ D, a * b = b * a) ∧
      (∀ a ∈ D, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card D ∧ ∀ u ∈ U, ∀ d ∈ D, d * u = u * d

/-- Bender and Glauberman, Theorem 8.1, when a normal nilpotent subgroup is not a p-group. -/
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
    ∃ U F D : Subgroup S, U ≤ F ∧ F ≤ M ∧ M ≤ normalizer (F : Set S) ∧ Group.IsNilpotent F ∧
      (∃! L : Subgroup S, IsCoatom L ∧ U ≤ L) ∧ (∀ a ∈ D, ∀ b ∈ D, a * b = b * a) ∧
      (∀ a ∈ D, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card D ∧ ∀ u ∈ U, ∀ d ∈ D, d * u = u * d

/-- Theorems 9.2 to 9.6, using the commuting witness from Theorem 8.1. -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) → (∀ K : Subgroup S, K ≠
  ⊤ → Group.IsSolvable K) → (∃ a b : S, a * b ≠ b * a) → (∀ (p q : ℕ) (P : Sylow p S) (A E Q R :
  Subgroup S), p.Prime → q.Prime → q ≠ p → A ≤ P → P ≤ normalizer (A : Set S) → (∀ a ∈ A, ∀ b ∈
  A, a * b = b * a) → P.1 ⊓ centralizer A ≤ A → E ≤ A → (∀ e ∈ E, e ^ p = 1) → p ^ 3 ≤ Nat.card
  E → (IsPGroup q Q ∧ A ≤ normalizer Q ∧ ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer T → Q ≤
  T → T = Q) → (IsPGroup q R ∧ A ≤ normalizer R ∧ ∀ T : Subgroup S, IsPGroup q T → A ≤
  normalizer T → R ≤ T → T = R) → ∃ K : Subgroup S, K ≤ centralizer (A : Set S) ∧ centralizer (A
  : Set S) ≤ normalizer (K : Set S) ∧ ¬ p ∣ Nat.card K ∧ ∃ k ∈ K, ∀ x, x ∈ R ↔ k⁻¹ * x * k ∈ Q)
  → (∀ (M N : Subgroup S) (p : ℕ) (E : Subgroup S), IsCoatom M → N ≤ M → M ≤ normalizer N →
  Group.IsNilpotent N → p.Prime → E ≤ N → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p =
  1) → p ^ 3 ≤ Nat.card E → ∃ U D : Subgroup S, (∃! L : Subgroup S, IsCoatom L ∧ U ≤ L) ∧ (∀ a ∈
  D, ∀ b ∈ D, a * b = b * a) ∧ (∀ a ∈ D, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card D ∧ ∀ u ∈ U, ∀ d ∈ D, d *
  u = u * d) → (∀ (M : Subgroup S) (p : ℕ) (B : Subgroup S), IsCoatom M → p.Prime → B ≤ M → (∀ a
  ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) → p ^ 2 ≤ Nat.card B → (∀ K : Subgroup S,
  B ≤ normalizer K → ¬ p ∣ Nat.card K → K ≤ M) → ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L) → ∀ (p q
  : ℕ) (A B : Subgroup S), p.Prime → q.Prime → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^
  p = 1) → p ^ 3 ≤ Nat.card A → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2
  ≤ Nat.card B → A ≤ centralizer B → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M

theorem main : H1 → H2 → H3 → OMA.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
  classical
  intro h1 h2 h3 S _ _ _ hodd hsol hnc ht _ _ h91
  apply h3 S hodd hsol hnc ht _ h91
  intro M N p E hM hNM hMN hN hp hEN hcomm hpow hcard
  by_cases hpgrp : ∀ F : Subgroup S, F ≤ M → M ≤ normalizer (F : Set S) →
      Group.IsNilpotent F → IsPGroup p F
  · obtain ⟨U, F, D, -, -, -, -, hUD⟩ :=
      h1 S hodd hsol hnc ht M N p E hM hNM hMN hN hp hEN hcomm hpow hcard hpgrp
    exact ⟨U, D, hUD⟩
  · push Not at hpgrp
    obtain ⟨U, F, D, -, -, -, -, hUD⟩ :=
      h2 S hodd hsol hnc ht M N p E hM hNM hMN hN hp hEN hcomm hpow hcard hpgrp
    exact ⟨U, D, hUD⟩

end OMA.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
