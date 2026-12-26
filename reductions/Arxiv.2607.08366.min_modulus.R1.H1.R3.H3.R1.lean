import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R3
import Mathlib

-- Credit: @bigdegenenergy
-- The center and exchange bounds follow Robert Renneson's classification.

namespace OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3_H3_R1

open Finset Arxiv.«2607.08366»
open scoped Classical

/-- Short odd boards satisfy the center bounds and the balanced row estimates. -/
def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), N % 2 = 1 →
    N + 1 < 2 ^ A.card → IsValidMod A →
    (∀ c g : ZMod N, [g, 2 * g, 4 * g, 8 * g].Nodup →
      (∀ x ∈ [g, 2 * g, 4 * g, 8 * g], x + c ∈ A) → False) →
    (∀ c : ZMod N, (A.filter fun b => b + b - c ∈ A).card ≤ 6) ∧
    (∀ c : ZMod N, (A.filter fun b => b + b - c ∈ A).card = 6 →
      (A.filter fun b => b + b - c ∈ A ∧
        (b + b - c) + (b + b - c) - c ∈ A).card ≤ 2) ∧
    (∀ (s : Finset (Finset (ZMod N) × Finset (ZMod N)))
        (P Q : (Finset (ZMod N) × Finset (ZMod N)) → Finset (ZMod N)) (z : ZMod N),
        (∀ i ∈ s, P i ⊆ A) →
        (∀ i ∈ s, Q i ⊆ A) →
        (∀ i ∈ s, Disjoint (P i) (Q i)) →
        (∀ i ∈ s, ∀ j ∈ s, P i = P j → Q i = Q j → i = j) →
        (∀ i ∈ s, (P i).val.sum - (Q i).val.sum = z) →
        (∀ i ∈ s, (P i).card = (Q i).card) →
        let rankTwo := (s.filter fun i => (P i).card = 2).card
        rankTwo ≤ 3 ∧
          ((∀ i ∈ s, 2 ≤ (P i).card) → ∀ e : ℚ, e = 0 ∨ e = 3 / 512 →
            (∑ i ∈ s, (1 : ℚ) / 2 ^ ((P i).card + (Q i).card)) ≤
              67 / 256 + e - e * rankTwo))

/-- The large-size exchange count forces a center with at least nine arrows. -/
def H2 : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), N % 2 = 1 → 100 ≤ A.card →
    N + 1 < 2 ^ A.card → IsValidMod A →
    (∀ c g : ZMod N, [g, 2 * g, 4 * g, 8 * g].Nodup →
      (∀ x ∈ [g, 2 * g, 4 * g, 8 * g], x + c ∈ A) → False) →
    (∀ (s : Finset (Finset (ZMod N) × Finset (ZMod N)))
        (P Q : (Finset (ZMod N) × Finset (ZMod N)) → Finset (ZMod N)) (z : ZMod N),
        (∀ i ∈ s, P i ⊆ A) →
        (∀ i ∈ s, Q i ⊆ A) →
        (∀ i ∈ s, Disjoint (P i) (Q i)) →
        (∀ i ∈ s, ∀ j ∈ s, P i = P j → Q i = Q j → i = j) →
        (∀ i ∈ s, (P i).val.sum - (Q i).val.sum = z) →
        (∀ i ∈ s, (P i).card = (Q i).card) →
        let rankTwo := (s.filter fun i => (P i).card = 2).card
        rankTwo ≤ 3 ∧
          ((∀ i ∈ s, 2 ≤ (P i).card) → ∀ e : ℚ, e = 0 ∨ e = 3 / 512 →
            (∑ i ∈ s, (1 : ℚ) / 2 ^ ((P i).card + (Q i).card)) ≤
              67 / 256 + e - e * rankTwo)) →
    ∃ c : ZMod N, 9 ≤ (A.filter fun b => b + b - c ∈ A).card

/-- At sizes six through fourteen, the exchange bounds force two large centers. -/
def H3 : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), N % 2 = 1 → 6 ≤ A.card → A.card ≤ 14 →
    N + 1 < 2 ^ A.card → IsValidMod A →
    (∀ c g : ZMod N, [g, 2 * g, 4 * g, 8 * g].Nodup →
      (∀ x ∈ [g, 2 * g, 4 * g, 8 * g], x + c ∈ A) → False) →
    (∀ c : ZMod N, (A.filter fun b => b + b - c ∈ A).card ≤ 6) →
    (∀ c : ZMod N, (A.filter fun b => b + b - c ∈ A).card = 6 →
      (A.filter fun b => b + b - c ∈ A ∧
        (b + b - c) + (b + b - c) - c ∈ A).card ≤ 2) →
    (∀ (s : Finset (Finset (ZMod N) × Finset (ZMod N)))
        (P Q : (Finset (ZMod N) × Finset (ZMod N)) → Finset (ZMod N)) (z : ZMod N),
        (∀ i ∈ s, P i ⊆ A) →
        (∀ i ∈ s, Q i ⊆ A) →
        (∀ i ∈ s, Disjoint (P i) (Q i)) →
        (∀ i ∈ s, ∀ j ∈ s, P i = P j → Q i = Q j → i = j) →
        (∀ i ∈ s, (P i).val.sum - (Q i).val.sum = z) →
        (∀ i ∈ s, (P i).card = (Q i).card) →
        let rankTwo := (s.filter fun i => (P i).card = 2).card
        rankTwo ≤ 3 ∧
          ((∀ i ∈ s, 2 ≤ (P i).card) → ∀ e : ℚ, e = 0 ∨ e = 3 / 512 →
            (∑ i ∈ s, (1 : ℚ) / 2 ^ ((P i).card + (Q i).card)) ≤
              67 / 256 + e - e * rankTwo)) →
    ∃ c d : ZMod N, c ≠ d ∧
      (A.filter fun b => b + b - c ∈ A).card = 6 ∧
      (let t := (A.filter fun b => b + b - d ∈ A).card
       (t = 6 ∧ 10 ≤ A.card ∧ A.card ≤ 14) ∨
         (t = 5 ∧ 10 ≤ A.card ∧ A.card ≤ 12) ∨ (t = 4 ∧ A.card = 10))

/-- From size fifteen to ninety-nine the profile inequalities exclude short boards. -/
def H4 : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), N % 2 = 1 → 15 ≤ A.card → A.card ≤ 99 →
    N + 1 < 2 ^ A.card → IsValidMod A →
    (∀ c g : ZMod N, [g, 2 * g, 4 * g, 8 * g].Nodup →
      (∀ x ∈ [g, 2 * g, 4 * g, 8 * g], x + c ∈ A) → False) →
    (∀ c : ZMod N, (A.filter fun b => b + b - c ∈ A).card ≤ 6) →
    (∀ c : ZMod N, (A.filter fun b => b + b - c ∈ A).card = 6 →
      (A.filter fun b => b + b - c ∈ A ∧
        (b + b - c) + (b + b - c) - c ∈ A).card ≤ 2) →
    (∀ (s : Finset (Finset (ZMod N) × Finset (ZMod N)))
        (P Q : (Finset (ZMod N) × Finset (ZMod N)) → Finset (ZMod N)) (z : ZMod N),
        (∀ i ∈ s, P i ⊆ A) →
        (∀ i ∈ s, Q i ⊆ A) →
        (∀ i ∈ s, Disjoint (P i) (Q i)) →
        (∀ i ∈ s, ∀ j ∈ s, P i = P j → Q i = Q j → i = j) →
        (∀ i ∈ s, (P i).val.sum - (Q i).val.sum = z) →
        (∀ i ∈ s, (P i).card = (Q i).card) →
        let rankTwo := (s.filter fun i => (P i).card = 2).card
        rankTwo ≤ 3 ∧
          ((∀ i ∈ s, 2 ≤ (P i).card) → ∀ e : ℚ, e = 0 ∨ e = 3 / 512 →
            (∑ i ∈ s, (1 : ℚ) / 2 ^ ((P i).card + (Q i).card)) ≤
              67 / 256 + e - e * rankTwo)) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3.H3 := by
  intro bounds density small middle N A odd size short valid noChain
  obtain ⟨cap, paths, sharp⟩ := bounds N A odd short valid noChain
  by_cases large : 100 ≤ A.card
  · obtain ⟨c, hc⟩ := density N A odd large short valid noChain sharp
    have limit := cap c
    omega
  by_cases low : A.card ≤ 14
  · obtain ⟨c, d, ne, six, other⟩ := small N A odd size low short valid noChain cap paths sharp
    exact ⟨c, d, ne, six, paths c six, other⟩
  · exact (middle N A odd (by omega) (by omega) short valid noChain cap paths sharp).elim

end OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3_H3_R1
