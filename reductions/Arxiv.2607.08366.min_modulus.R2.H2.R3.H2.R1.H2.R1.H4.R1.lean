import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
Partition the finite profile range by set size.
-/

-- Credit: @bigdegenenergy
-- Adapted from Robert Renneson, with proofs developed by GPT-6.3 Astra.
-- https://github.com/sidequestbob/fonollosa-minimum-modulus
-- SPDX-License-Identifier: Apache-2.0

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R1_H2_R1_H4_R1

open Finset Arxiv.«2607.08366»
open scoped Classical

def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), N % 2 = 1 → 7 ≤ A.card → A.card ≤ 8 →
    N + 1 < 2 ^ A.card → IsValidMod A →
    (∀ c g : ZMod N, [g, 2 * g, 4 * g, 8 * g].Nodup →
      (∀ x ∈ [g, 2 * g, 4 * g, 8 * g], x + c ∈ A) → False) →
    (∀ c : ZMod N, (A.filter fun b => b + b - c ∈ A).card ≤ 6) →
    (∀ c : ZMod N, (A.filter fun b => b + b - c ∈ A).card = 6 →
      (A.filter fun b => b + b - c ∈ A ∧
        (b + b - c) + (b + b - c) - c ∈ A).card ≤ 2) →
    (∀ (s : Finset (Finset (ZMod N) × Finset (ZMod N)))
      (P Q : (Finset (ZMod N) × Finset (ZMod N)) → Finset (ZMod N)) (z : ZMod N),
      (∀ i ∈ s, P i ⊆ A) → (∀ i ∈ s, Q i ⊆ A) → (∀ i ∈ s, Disjoint (P i) (Q i)) →
      (∀ i ∈ s, ∀ j ∈ s, P i = P j → Q i = Q j → i = j) →
      (∀ i ∈ s, (P i).val.sum - (Q i).val.sum = z) →
      (∀ i ∈ s, (P i).card = (Q i).card) →
      let r := (s.filter fun i => (P i).card = 2).card
      r ≤ 3 ∧ ((∀ i ∈ s, 2 ≤ (P i).card) → ∀ e : ℚ, e = 0 ∨ e = 3 / 512 →
        (∑ i ∈ s, (1 : ℚ) / 2 ^ ((P i).card + (Q i).card)) ≤ 67 / 256 + e - e * r)) →
    (∀ c d : ZMod N, c ≠ d →
      (A.filter fun b => b + b - c ∈ A).card = 6 →
      (let t := (A.filter fun b => b + b - d ∈ A).card
       (t = 6 ∧ 10 ≤ A.card ∧ A.card ≤ 14) ∨
         (t = 5 ∧ 10 ≤ A.card ∧ A.card ≤ 12) ∨ (t = 4 ∧ A.card = 10)) → False) → False

def H2 : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), N % 2 = 1 → 9 ≤ A.card → A.card ≤ 14 →
    N + 1 < 2 ^ A.card → IsValidMod A →
    (∀ c g : ZMod N, [g, 2 * g, 4 * g, 8 * g].Nodup →
      (∀ x ∈ [g, 2 * g, 4 * g, 8 * g], x + c ∈ A) → False) →
    (∀ c : ZMod N, (A.filter fun b => b + b - c ∈ A).card ≤ 6) →
    (∀ c : ZMod N, (A.filter fun b => b + b - c ∈ A).card = 6 →
      (A.filter fun b => b + b - c ∈ A ∧
        (b + b - c) + (b + b - c) - c ∈ A).card ≤ 2) →
    (∀ (s : Finset (Finset (ZMod N) × Finset (ZMod N)))
      (P Q : (Finset (ZMod N) × Finset (ZMod N)) → Finset (ZMod N)) (z : ZMod N),
      (∀ i ∈ s, P i ⊆ A) → (∀ i ∈ s, Q i ⊆ A) → (∀ i ∈ s, Disjoint (P i) (Q i)) →
      (∀ i ∈ s, ∀ j ∈ s, P i = P j → Q i = Q j → i = j) →
      (∀ i ∈ s, (P i).val.sum - (Q i).val.sum = z) →
      (∀ i ∈ s, (P i).card = (Q i).card) →
      let r := (s.filter fun i => (P i).card = 2).card
      r ≤ 3 ∧ ((∀ i ∈ s, 2 ≤ (P i).card) → ∀ e : ℚ, e = 0 ∨ e = 3 / 512 →
        (∑ i ∈ s, (1 : ℚ) / 2 ^ ((P i).card + (Q i).card)) ≤ 67 / 256 + e - e * r)) →
    (∀ c d : ZMod N, c ≠ d →
      (A.filter fun b => b + b - c ∈ A).card = 6 →
      (let t := (A.filter fun b => b + b - d ∈ A).card
       (t = 6 ∧ 10 ≤ A.card ∧ A.card ≤ 14) ∨
         (t = 5 ∧ 10 ≤ A.card ∧ A.card ≤ 12) ∨ (t = 4 ∧ A.card = 10)) → False) → False

def H3 : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), N % 2 = 1 → 15 ≤ A.card → A.card ≤ 45 →
    N + 1 < 2 ^ A.card → IsValidMod A →
    (∀ c g : ZMod N, [g, 2 * g, 4 * g, 8 * g].Nodup →
      (∀ x ∈ [g, 2 * g, 4 * g, 8 * g], x + c ∈ A) → False) →
    (∀ c : ZMod N, (A.filter fun b => b + b - c ∈ A).card ≤ 6) →
    (∀ c : ZMod N, (A.filter fun b => b + b - c ∈ A).card = 6 →
      (A.filter fun b => b + b - c ∈ A ∧
        (b + b - c) + (b + b - c) - c ∈ A).card ≤ 2) →
    (∀ (s : Finset (Finset (ZMod N) × Finset (ZMod N)))
      (P Q : (Finset (ZMod N) × Finset (ZMod N)) → Finset (ZMod N)) (z : ZMod N),
      (∀ i ∈ s, P i ⊆ A) → (∀ i ∈ s, Q i ⊆ A) → (∀ i ∈ s, Disjoint (P i) (Q i)) →
      (∀ i ∈ s, ∀ j ∈ s, P i = P j → Q i = Q j → i = j) →
      (∀ i ∈ s, (P i).val.sum - (Q i).val.sum = z) →
      (∀ i ∈ s, (P i).card = (Q i).card) →
      let r := (s.filter fun i => (P i).card = 2).card
      r ≤ 3 ∧ ((∀ i ∈ s, 2 ≤ (P i).card) → ∀ e : ℚ, e = 0 ∨ e = 3 / 512 →
        (∑ i ∈ s, (1 : ℚ) / 2 ^ ((P i).card + (Q i).card)) ≤ 67 / 256 + e - e * r)) →
    (∀ c d : ZMod N, c ≠ d →
      (A.filter fun b => b + b - c ∈ A).card = 6 →
      (let t := (A.filter fun b => b + b - d ∈ A).card
       (t = 6 ∧ 10 ≤ A.card ∧ A.card ≤ 14) ∨
         (t = 5 ∧ 10 ≤ A.card ∧ A.card ≤ 12) ∨ (t = 4 ∧ A.card = 10)) → False) → False

def H4 : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), N % 2 = 1 → 46 ≤ A.card → A.card ≤ 99 →
    N + 1 < 2 ^ A.card → IsValidMod A →
    (∀ c g : ZMod N, [g, 2 * g, 4 * g, 8 * g].Nodup →
      (∀ x ∈ [g, 2 * g, 4 * g, 8 * g], x + c ∈ A) → False) →
    (∀ c : ZMod N, (A.filter fun b => b + b - c ∈ A).card ≤ 6) →
    (∀ c : ZMod N, (A.filter fun b => b + b - c ∈ A).card = 6 →
      (A.filter fun b => b + b - c ∈ A ∧
        (b + b - c) + (b + b - c) - c ∈ A).card ≤ 2) →
    (∀ (s : Finset (Finset (ZMod N) × Finset (ZMod N)))
      (P Q : (Finset (ZMod N) × Finset (ZMod N)) → Finset (ZMod N)) (z : ZMod N),
      (∀ i ∈ s, P i ⊆ A) → (∀ i ∈ s, Q i ⊆ A) → (∀ i ∈ s, Disjoint (P i) (Q i)) →
      (∀ i ∈ s, ∀ j ∈ s, P i = P j → Q i = Q j → i = j) →
      (∀ i ∈ s, (P i).val.sum - (Q i).val.sum = z) →
      (∀ i ∈ s, (P i).card = (Q i).card) →
      let r := (s.filter fun i => (P i).card = 2).card
      r ≤ 3 ∧ ((∀ i ∈ s, 2 ≤ (P i).card) → ∀ e : ℚ, e = 0 ∨ e = 3 / 512 →
        (∑ i ∈ s, (1 : ℚ) / 2 ^ ((P i).card + (Q i).card)) ≤ 67 / 256 + e - e * r)) →
    (∀ c d : ZMod N, c ≠ d →
      (A.filter fun b => b + b - c ∈ A).card = 6 →
      (let t := (A.filter fun b => b + b - d ∈ A).card
       (t = 6 ∧ 10 ≤ A.card ∧ A.card ≤ 14) ∨
         (t = 5 ∧ 10 ≤ A.card ∧ A.card ≤ 12) ∨ (t = 4 ∧ A.card = 10)) → False) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R1_H2_R1.H4 := by
  intro first second third fourth N A odd lo hi short valid chain cap paths sharp pair
  by_cases a : A.card ≤ 8
  · exact first N A odd lo a short valid chain cap paths sharp pair
  by_cases b : A.card ≤ 14
  · exact second N A odd (by omega) b short valid chain cap paths sharp pair
  by_cases c : A.card ≤ 45
  · exact third N A odd (by omega) c short valid chain cap paths sharp pair
  · exact fourth N A odd (by omega) hi short valid chain cap paths sharp pair

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R1_H2_R1_H4_R1
