import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2
import Mathlib

-- Source: https://github.com/sidequestbob/fonollosa-minimum-modulus (v1.0.0)
-- Credit: Robert Renneson (CC BY 4.0, https://doi.org/10.5281/zenodo.25136977)

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2_H3_R1
open Finset Arxiv.«2607.08366»
open scoped Classical

def H1 : Prop :=
  ∀ {M : ℕ} [NeZero M] {A : Finset (ZMod M)},
    IsValidMod A → (∀ x ∈ A, ∀ y ∈ A, x + x = y + y → x = y) → (∀ {s : Finset (Finset (ZMod M) × Finset (ZMod M))} {z : ZMod M},
      (∀ i ∈ s, i.1 ⊆ A ∧ i.2 ⊆ A ∧ Disjoint i.1 i.2 ∧ i.1.val.sum - i.2.val.sum = z ∧ i.1.card = i.2.card ∧ 2 ≤ i.1.card) →
      (∑ i ∈ s, (1 : ℚ) / 2 ^ (i.1.card + i.2.card)) ≤ 67 / 256)

def H2 : Prop :=
  ∀ {M : ℕ} [NeZero M] {A : Finset (ZMod M)},
    (∀ {s : Finset (Finset (ZMod M) × Finset (ZMod M))} {z : ZMod M},
      (∀ i ∈ s, i.1 ⊆ A ∧ i.2 ⊆ A ∧ Disjoint i.1 i.2 ∧ i.1.val.sum - i.2.val.sum = z ∧ i.1.card = i.2.card ∧ 2 ≤ i.1.card) →
      (∑ i ∈ s, (1 : ℚ) / 2 ^ (i.1.card + i.2.card)) ≤ 67 / 256) →
    IsValidMod A → (∀ x ∈ A, ∀ y ∈ A, x + x = y + y → x = y) →
    100 ≤ A.card → M < 2 ^ A.card →
    (∀ c : ZMod M, (A.filter (fun x => x + x - c ∈ A)).card ≤ 6) → False

def H3 : Prop :=
  ∀ {M : ℕ} [NeZero M] {A : Finset (ZMod M)},
    IsValidMod A → (∀ x ∈ A, ∀ y ∈ A, x + x = y + y → x = y) →
    6 ≤ A.card → A.card ≤ 99 → M < 2 ^ A.card →
    (∀ c b : ZMod M,
      b ∈ A.filter (fun x => x + x - c ∈ A) →
      b + b - c ∈ A.filter (fun x => x + x - c ∈ A) →
      (b + b - c) + (b + b - c) - c ∈ A.filter (fun x => x + x - c ∈ A) →
      ¬ [b, b + b - c, (b + b - c) + (b + b - c) - c,
         ((b + b - c) + (b + b - c) - c) + ((b + b - c) + (b + b - c) - c) - c].Nodup) →
    (∀ c : ZMod M, (A.filter (fun x => x + x - c ∈ A)).card ≤ 6) →
    (∀ c : ZMod M, (A.filter (fun x => x + x - c ∈ A)).card = 6 →
      ((A.filter (fun x => x + x - c ∈ A)).filter (fun b => b + b - c ∈ A.filter (fun x => x + x - c ∈ A))).card ≤ 2) →
    ∃ c d : ZMod M, c ≠ d ∧ (A.filter (fun x => x + x - c ∈ A)).card = 6 ∧
      (((A.filter (fun x => x + x - d ∈ A)).card = 6 ∧ 10 ≤ A.card ∧ A.card ≤ 14) ∨
       ((A.filter (fun x => x + x - d ∈ A)).card = 5 ∧ 10 ≤ A.card ∧ A.card ≤ 12) ∨
       ((A.filter (fun x => x + x - d ∈ A)).card = 4 ∧ A.card = 10))

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2.H3 := by
  intro h1 h2 h3 M _ A hvm hinj hn short _ hno4 hsix hfew
  by_cases h100 : 100 ≤ A.card
  · exact False.elim (h2 (h1 hvm hinj) hvm hinj h100 short hsix)
  · exact h3 hvm hinj hn (by omega) short hno4 hsix hfew

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2_H3_R1
