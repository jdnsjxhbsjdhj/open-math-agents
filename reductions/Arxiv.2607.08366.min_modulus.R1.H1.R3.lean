import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof outline from Robert Renneson, Fonollosa’s minimum-modulus conjecture.
-- https://hexagonmath.org/pdf/2612.01482v1

namespace OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3

open Finset Arxiv.«2607.08366»

def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), N % 2 = 1 → #A ≤ 5 →
    IsValidMod A → 2 ^ #A ≤ N + 1

def H2 : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), N % 2 = 1 → N + 1 < 2 ^ #A →
    IsValidMod A →
    ∀ c g : ZMod N, [g, 2 * g, 4 * g, 8 * g].Nodup →
      (∀ x ∈ [g, 2 * g, 4 * g, 8 * g], x + c ∈ A) → False

def H3 : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), N % 2 = 1 → 6 ≤ #A →
    N + 1 < 2 ^ #A → IsValidMod A →
    (∀ c g : ZMod N, [g, 2 * g, 4 * g, 8 * g].Nodup →
      (∀ x ∈ [g, 2 * g, 4 * g, 8 * g], x + c ∈ A) → False) →
    ∃ c d : ZMod N, c ≠ d ∧
      #(A.filter fun b => b + b - c ∈ A) = 6 ∧
      #(A.filter fun b => b + b - c ∈ A ∧
        (b + b - c) + (b + b - c) - c ∈ A) ≤ 2 ∧
      let t := #(A.filter fun b => b + b - d ∈ A)
      (t = 6 ∧ 10 ≤ #A ∧ #A ≤ 14) ∨
        (t = 5 ∧ 10 ≤ #A ∧ #A ≤ 12) ∨ (t = 4 ∧ #A = 10)

def H4 : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), N % 2 = 1 →
    N + 1 < 2 ^ #A → IsValidMod A →
    ∀ c d : ZMod N, c ≠ d →
      #(A.filter fun b => b + b - c ∈ A) = 6 →
      #(A.filter fun b => b + b - c ∈ A ∧
        (b + b - c) + (b + b - c) - c ∈ A) ≤ 2 →
      (let t := #(A.filter fun b => b + b - d ∈ A)
       (t = 6 ∧ 10 ≤ #A ∧ #A ≤ 14) ∨
         (t = 5 ∧ 10 ≤ #A ∧ #A ≤ 12) ∨ (t = 4 ∧ #A = 10)) →
      False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_08366_min_modulus_R1.H1 := by
  intro small chain locate exclude n N odd A card valid
  subst n
  by_cases size : #A ≤ 5
  · exact small N A odd size valid
  by_contra! short
  obtain ⟨c, d, ne, six, starts, cases⟩ :=
    locate N A odd (by omega) short valid (chain N A odd short valid)
  exact exclude N A odd short valid c d ne six starts cases

end OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3
