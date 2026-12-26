import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H4_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H4_R1_H1_R1

open Finset Arxiv.«2607.08366»

def H1 : Prop :=
  ∀ k p : ℕ, k ≤ 300 → 8 ≤ k → p.Prime → p < minModulus k →
    ∀ B : Finset (ZMod p), B.card = k → ¬ IsValidMod B

def H2 : Prop :=
  ∀ k p : ℕ, 300 < k → 8 ≤ k → p.Prime → p < minModulus k →
    ∀ B : Finset (ZMod p), B.card = k → ¬ IsValidMod B

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H4_R1.H1 := by
  intro h1 h2 k p
  by_cases hle : k ≤ 300
  · exact h1 k p hle
  · exact h2 k p (by omega)

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H4_R1_H1_R1
