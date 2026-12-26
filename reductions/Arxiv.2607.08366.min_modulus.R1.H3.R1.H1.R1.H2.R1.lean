import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H3_R1_H1_R1

/-!
Split H2 at s = 300.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R1_H3_R1_H1_R1_H2_R1

open Finset Arxiv.«2607.08366»
open OMA.R_Arxiv_2607_08366_min_modulus_R1 (isValidMod_subset)

def H1 : Prop :=
  ∀ s M : ℕ, s ≤ 300 → 4 ≤ s → M = 2^s - 1 →
    ∀ B : Finset (ZMod M), #B = s+1 →
    ∀ b : ZMod M → ZMod 2, (∀ p, 2 ≤ #(B.filter fun a => b a ≠ p)) →
    ∃ m : ZMod M → ℕ, (∑ a ∈ B, m a) = #B ∧ (∃ a ∈ B, m a ≠ 1) ∧
      (∑ a ∈ B, ((m a : ℤ)-1) • a = 0) ∧
      ∑ a ∈ B, ((m a : ℤ)-1) • b a = 0

def H2 : Prop :=
  ∀ s M : ℕ, 300 < s → 4 ≤ s → M = 2^s - 1 →
    ∀ B : Finset (ZMod M), #B = s+1 →
    ∀ b : ZMod M → ZMod 2, (∀ p, 2 ≤ #(B.filter fun a => b a ≠ p)) →
    ∃ m : ZMod M → ℕ, (∑ a ∈ B, m a) = #B ∧ (∃ a ∈ B, m a ≠ 1) ∧
      (∑ a ∈ B, ((m a : ℤ)-1) • a = 0) ∧
      ∑ a ∈ B, ((m a : ℤ)-1) • b a = 0

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 s M
  by_cases hle : s ≤ 300
  · exact h1 s M hle
  · exact h2 s M (by omega)

end OMA.R_Arxiv_2607_08366_min_modulus_R1_H3_R1_H1_R1_H2_R1
