import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2_H3_R1_H3_R1
import Mathlib

-- Source: https://github.com/sidequestbob/fonollosa-minimum-modulus (v1.0.0)
-- Credit: Robert Renneson (CC BY 4.0, https://doi.org/10.5281/zenodo.25136977)

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2_H3_R1_H3_R1_H3_R1
open Finset Arxiv.«2607.08366»
open scoped Classical

def H1 : Prop :=
  ∀ {M : ℕ} [NeZero M] {A : Finset (ZMod M)},
    IsValidMod A → (∀ x ∈ A, ∀ y ∈ A, x + x = y + y → x = y) →
    ∀ {s : Finset (Finset (ZMod M) × Finset (ZMod M))} {z : ZMod M},
      (∀ i ∈ s, i.1 ⊆ A ∧ i.2 ⊆ A ∧ Disjoint i.1 i.2 ∧ i.1.val.sum - i.2.val.sum = z ∧ i.1.card = i.2.card + 1 ∧ 1 ≤ i.2.card) →
      (∑ i ∈ s, (1 : ℚ) / 2 ^ (i.1.card + i.2.card)) ≤ 9 / 32

def H2 : Prop :=
  ∀ {M : ℕ} [NeZero M] {A : Finset (ZMod M)},
    let D := fun c : ZMod M => A.filter (fun x => x + x - c ∈ A)
    IsValidMod A → (∀ x ∈ A, ∀ y ∈ A, x + x = y + y → x = y) →
    6 ≤ A.card → A.card ≤ 20 → M < 2 ^ A.card →
    (∀ c b : ZMod M, b ∈ D c → b + b - c ∈ D c → (b + b - c) + (b + b - c) - c ∈ D c →
      ¬ [b, b + b - c, (b + b - c) + (b + b - c) - c,
         ((b + b - c) + (b + b - c) - c) + ((b + b - c) + (b + b - c) - c) - c].Nodup) →
    (∀ c : ZMod M, (D c).card ≤ 6) →
    (∀ c : ZMod M, (D c).card = 6 → ((D c).filter (fun b => b + b - c ∈ D c)).card ≤ 2) →
    (∀ {s : Finset (Finset (ZMod M) × Finset (ZMod M))} {z : ZMod M},
      (∀ i ∈ s, i.1 ⊆ A ∧ i.2 ⊆ A ∧ Disjoint i.1 i.2 ∧ i.1.val.sum - i.2.val.sum = z ∧ i.1.card = i.2.card) →
      (s.filter (fun i => i.1.card = 2)).card ≤ 3 ∧
      ((∀ i ∈ s, 2 ≤ i.1.card) → ∀ e : ℚ, e = 0 ∨ e = 3 / 512 →
        (∑ i ∈ s, (1 : ℚ) / 2 ^ (i.1.card + i.2.card)) ≤
          67 / 256 + e - e * ((s.filter (fun i => i.1.card = 2)).card : ℚ))) →
    (∀ {s : Finset (Finset (ZMod M) × Finset (ZMod M))} {z : ZMod M},
      (∀ i ∈ s, i.1 ⊆ A ∧ i.2 ⊆ A ∧ Disjoint i.1 i.2 ∧ i.1.val.sum - i.2.val.sum = z ∧ i.1.card = i.2.card + 1) →
      (s.filter (fun i => i.2.card = 1)).card ≤ 2) →
    (∀ {s : Finset (Finset (ZMod M) × Finset (ZMod M))} {z : ZMod M},
      (∀ i ∈ s, i.1 ⊆ A ∧ i.2 ⊆ A ∧ Disjoint i.1 i.2 ∧ i.1.val.sum - i.2.val.sum = z ∧ i.1.card = i.2.card + 1 ∧ 1 ≤ i.2.card) →
      (∑ i ∈ s, (1 : ℚ) / 2 ^ (i.1.card + i.2.card)) ≤ 9 / 32) →
    (∀ b : ZMod M, (univ.filter (fun c => b ∈ D c ∧ 3 ≤ (D c).card)).card ≤ 3) →
    (∀ c d : ZMod M, c ≠ d → 4 ≤ (D c).card → 3 ≤ (D d).card → Disjoint (D c) (D d)) →
    ∃ c d : ZMod M, c ≠ d ∧ (D c).card = 6 ∧ (((D d).card = 6 ∧ 10 ≤ A.card ∧ A.card ≤ 14) ∨ ((D d).card = 5 ∧ 10 ≤ A.card ∧ A.card ≤ 12) ∨ ((D d).card = 4 ∧ A.card = 10))

def H3 : Prop :=
  ∀ {M : ℕ} [NeZero M] {A : Finset (ZMod M)},
    let D := fun c : ZMod M => A.filter (fun x => x + x - c ∈ A)
    IsValidMod A → (∀ x ∈ A, ∀ y ∈ A, x + x = y + y → x = y) →
    21 ≤ A.card → A.card ≤ 34 → M < 2 ^ A.card →
    (∀ c b : ZMod M, b ∈ D c → b + b - c ∈ D c → (b + b - c) + (b + b - c) - c ∈ D c →
      ¬ [b, b + b - c, (b + b - c) + (b + b - c) - c,
         ((b + b - c) + (b + b - c) - c) + ((b + b - c) + (b + b - c) - c) - c].Nodup) →
    (∀ c : ZMod M, (D c).card ≤ 6) →
    (∀ c : ZMod M, (D c).card = 6 → ((D c).filter (fun b => b + b - c ∈ D c)).card ≤ 2) →
    (∀ {s : Finset (Finset (ZMod M) × Finset (ZMod M))} {z : ZMod M},
      (∀ i ∈ s, i.1 ⊆ A ∧ i.2 ⊆ A ∧ Disjoint i.1 i.2 ∧ i.1.val.sum - i.2.val.sum = z ∧ i.1.card = i.2.card) →
      (s.filter (fun i => i.1.card = 2)).card ≤ 3 ∧
      ((∀ i ∈ s, 2 ≤ i.1.card) → ∀ e : ℚ, e = 0 ∨ e = 3 / 512 →
        (∑ i ∈ s, (1 : ℚ) / 2 ^ (i.1.card + i.2.card)) ≤
          67 / 256 + e - e * ((s.filter (fun i => i.1.card = 2)).card : ℚ))) →
    (∀ {s : Finset (Finset (ZMod M) × Finset (ZMod M))} {z : ZMod M},
      (∀ i ∈ s, i.1 ⊆ A ∧ i.2 ⊆ A ∧ Disjoint i.1 i.2 ∧ i.1.val.sum - i.2.val.sum = z ∧ i.1.card = i.2.card + 1) →
      (s.filter (fun i => i.2.card = 1)).card ≤ 2) →
    (∀ {s : Finset (Finset (ZMod M) × Finset (ZMod M))} {z : ZMod M},
      (∀ i ∈ s, i.1 ⊆ A ∧ i.2 ⊆ A ∧ Disjoint i.1 i.2 ∧ i.1.val.sum - i.2.val.sum = z ∧ i.1.card = i.2.card + 1 ∧ 1 ≤ i.2.card) →
      (∑ i ∈ s, (1 : ℚ) / 2 ^ (i.1.card + i.2.card)) ≤ 9 / 32) →
    (∀ b : ZMod M, (univ.filter (fun c => b ∈ D c ∧ 3 ≤ (D c).card)).card ≤ 3) →
    (∀ c d : ZMod M, c ≠ d → 4 ≤ (D c).card → 3 ≤ (D d).card → Disjoint (D c) (D d)) →
    False

def H4 : Prop :=
  ∀ {M : ℕ} [NeZero M] {A : Finset (ZMod M)},
    let D := fun c : ZMod M => A.filter (fun x => x + x - c ∈ A)
    IsValidMod A → (∀ x ∈ A, ∀ y ∈ A, x + x = y + y → x = y) →
    35 ≤ A.card → A.card ≤ 56 → M < 2 ^ A.card →
    (∀ c b : ZMod M, b ∈ D c → b + b - c ∈ D c → (b + b - c) + (b + b - c) - c ∈ D c →
      ¬ [b, b + b - c, (b + b - c) + (b + b - c) - c,
         ((b + b - c) + (b + b - c) - c) + ((b + b - c) + (b + b - c) - c) - c].Nodup) →
    (∀ c : ZMod M, (D c).card ≤ 6) →
    (∀ c : ZMod M, (D c).card = 6 → ((D c).filter (fun b => b + b - c ∈ D c)).card ≤ 2) →
    (∀ {s : Finset (Finset (ZMod M) × Finset (ZMod M))} {z : ZMod M},
      (∀ i ∈ s, i.1 ⊆ A ∧ i.2 ⊆ A ∧ Disjoint i.1 i.2 ∧ i.1.val.sum - i.2.val.sum = z ∧ i.1.card = i.2.card) →
      (s.filter (fun i => i.1.card = 2)).card ≤ 3 ∧
      ((∀ i ∈ s, 2 ≤ i.1.card) → ∀ e : ℚ, e = 0 ∨ e = 3 / 512 →
        (∑ i ∈ s, (1 : ℚ) / 2 ^ (i.1.card + i.2.card)) ≤
          67 / 256 + e - e * ((s.filter (fun i => i.1.card = 2)).card : ℚ))) →
    (∀ {s : Finset (Finset (ZMod M) × Finset (ZMod M))} {z : ZMod M},
      (∀ i ∈ s, i.1 ⊆ A ∧ i.2 ⊆ A ∧ Disjoint i.1 i.2 ∧ i.1.val.sum - i.2.val.sum = z ∧ i.1.card = i.2.card + 1) →
      (s.filter (fun i => i.2.card = 1)).card ≤ 2) →
    (∀ {s : Finset (Finset (ZMod M) × Finset (ZMod M))} {z : ZMod M},
      (∀ i ∈ s, i.1 ⊆ A ∧ i.2 ⊆ A ∧ Disjoint i.1 i.2 ∧ i.1.val.sum - i.2.val.sum = z ∧ i.1.card = i.2.card + 1 ∧ 1 ≤ i.2.card) →
      (∑ i ∈ s, (1 : ℚ) / 2 ^ (i.1.card + i.2.card)) ≤ 9 / 32) →
    (∀ b : ZMod M, (univ.filter (fun c => b ∈ D c ∧ 3 ≤ (D c).card)).card ≤ 3) →
    (∀ c d : ZMod M, c ≠ d → 4 ≤ (D c).card → 3 ≤ (D d).card → Disjoint (D c) (D d)) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 M _ A
  dsimp only
  intro hvm hinj hlo hhi short hno4 hsix hfew hbal hgain hinc hdisj
  have hgain1 := fun {s z} hall => h1 hvm hinj (s := s) (z := z) hall
  by_cases hc2 : A.card ≤ 20
  · exact h2 hvm hinj (by omega) (by omega) short hno4 hsix hfew hbal hgain hgain1 hinc hdisj
  by_cases hc3 : A.card ≤ 34
  · exact False.elim (h3 hvm hinj (by omega) (by omega) short hno4 hsix hfew hbal hgain hgain1 hinc hdisj)
  exact False.elim (h4 hvm hinj (by omega) (by omega) short hno4 hsix hfew hbal hgain hgain1 hinc hdisj)

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2_H3_R1_H3_R1_H3_R1
