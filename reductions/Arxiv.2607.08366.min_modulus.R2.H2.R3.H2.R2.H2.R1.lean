import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2
import Mathlib

-- Source: https://github.com/sidequestbob/fonollosa-minimum-modulus (v1.0.0)
-- Credit: Robert Renneson (CC BY 4.0, https://doi.org/10.5281/zenodo.25136977)

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2_H2_R1
open Finset Arxiv.«2607.08366»
open scoped Classical

def H1 : Prop :=
  ∀ {M : ℕ} [NeZero M] {A : Finset (ZMod M)},
    IsValidMod A → (∀ x ∈ A, ∀ y ∈ A, x + x = y + y → x = y) → (∀ {s : Finset (Finset (ZMod M) × Finset (ZMod M))} {z : ZMod M},
      (∀ i ∈ s, i.1 ⊆ A ∧ i.2 ⊆ A ∧ Disjoint i.1 i.2 ∧ i.1.val.sum - i.2.val.sum = z ∧ i.1.card = i.2.card ∧ 2 ≤ i.1.card) →
      (∑ i ∈ s, (1 : ℚ) / 2 ^ (i.1.card + i.2.card)) ≤ 67 / 256) ∧
    (∀ {s C : Finset (Finset (ZMod M) × Finset (ZMod M))} {z z' : ZMod M},
      (∀ i ∈ s, i.1 ⊆ A ∧ i.2 ⊆ A ∧ Disjoint i.1 i.2) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ x ∈ i.1, x ∈ j.2) →
      (∀ i ∈ s, i ∈ C → 1 ≤ i.1.card ∧ i.2.card = i.1.card + 1 ∧ i.1.val.sum - i.2.val.sum = z) →
      (∀ i ∈ s, i ∉ C → ((i.2.card = i.1.card + 1 ∧ i.1.val.sum - i.2.val.sum = z') ∨ i.2.card = i.1.card + 2)) →
      ((∑ i ∈ s, (if i ∈ C then (2 : ℚ) else 1) * (1 / 2 ^ (i.1.card + i.2.card))) ≤ 135 / 232 ∧
       ((∃ a, ∀ i ∈ s, a ∈ i.2) → (∀ i ∈ s, i.2.card = i.1.card + 1 → 1 ≤ i.1.card) →
        (∑ i ∈ s, (if i ∈ C then (2 : ℚ) else 1) * (1 / 2 ^ (i.1.card + i.2.card))) ≤ 1 / 2)))

def H2 : Prop :=
  ∀ {M : ℕ} [NeZero M] {A : Finset (ZMod M)},
    (∀ {B : Finset (ZMod M)}, IsValidMod B → (∀ x ∈ B, ∀ y ∈ B, x + x = y + y → x = y) → (∀ {s : Finset (Finset (ZMod M) × Finset (ZMod M))} {z : ZMod M},
      (∀ i ∈ s, i.1 ⊆ B ∧ i.2 ⊆ B ∧ Disjoint i.1 i.2 ∧ i.1.val.sum - i.2.val.sum = z ∧ i.1.card = i.2.card ∧ 2 ≤ i.1.card) →
      (∑ i ∈ s, (1 : ℚ) / 2 ^ (i.1.card + i.2.card)) ≤ 67 / 256) ∧
    (∀ {s C : Finset (Finset (ZMod M) × Finset (ZMod M))} {z z' : ZMod M},
      (∀ i ∈ s, i.1 ⊆ B ∧ i.2 ⊆ B ∧ Disjoint i.1 i.2) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ x ∈ i.1, x ∈ j.2) →
      (∀ i ∈ s, i ∈ C → 1 ≤ i.1.card ∧ i.2.card = i.1.card + 1 ∧ i.1.val.sum - i.2.val.sum = z) →
      (∀ i ∈ s, i ∉ C → ((i.2.card = i.1.card + 1 ∧ i.1.val.sum - i.2.val.sum = z') ∨ i.2.card = i.1.card + 2)) →
      ((∑ i ∈ s, (if i ∈ C then (2 : ℚ) else 1) * (1 / 2 ^ (i.1.card + i.2.card))) ≤ 135 / 232 ∧
       ((∃ a, ∀ i ∈ s, a ∈ i.2) → (∀ i ∈ s, i.2.card = i.1.card + 1 → 1 ≤ i.1.card) →
        (∑ i ∈ s, (if i ∈ C then (2 : ℚ) else 1) * (1 / 2 ^ (i.1.card + i.2.card))) ≤ 1 / 2)))) →
    IsValidMod A → (∀ x ∈ A, ∀ y ∈ A, x + x = y + y → x = y) → M < 2 ^ A.card →
    (∀ c b : ZMod M,
      b ∈ A.filter (fun x => x + x - c ∈ A) →
      b + b - c ∈ A.filter (fun x => x + x - c ∈ A) →
      (b + b - c) + (b + b - c) - c ∈ A.filter (fun x => x + x - c ∈ A) →
      ¬ [b, b + b - c, (b + b - c) + (b + b - c) - c,
         ((b + b - c) + (b + b - c) - c) + ((b + b - c) + (b + b - c) - c) - c].Nodup) →
    (∀ c : ZMod M, (A.filter (fun x => x + x - c ∈ A)).card ≤ 6) ∧
    (∀ c : ZMod M, (A.filter (fun x => x + x - c ∈ A)).card = 6 →
      ((A.filter (fun x => x + x - c ∈ A)).filter (fun b => b + b - c ∈ A.filter (fun x => x + x - c ∈ A))).card ≤ 2)

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2.H2 := by
  intro h1 h2 M _ A hvm hinj short hno4
  exact h2 (fun hb hi => h1 hb hi) hvm hinj short hno4

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2_H2_R1
