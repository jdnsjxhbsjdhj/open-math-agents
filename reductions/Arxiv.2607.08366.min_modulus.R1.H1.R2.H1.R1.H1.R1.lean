import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R1

/-!
Split H1 at N = 300.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R1_H1_R1

open Finset Arxiv.«2607.08366»
open scoped Pointwise

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → N % 2 = 1 → ∀ A : Finset (ZMod N), #A = 9 → IsValidMod A →
    1494 < ∑ p ∈ A.offDiag,
      #(((A.powersetCard 3).image fun P => 2 * p.1 + ∑ x ∈ P, x) ∩
        ((A.powersetCard 3).image fun P => 2 * p.2 + ∑ x ∈ P, x)) →
    381 ≤ #(A + A + A + A + A)

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → N % 2 = 1 → ∀ A : Finset (ZMod N), #A = 9 → IsValidMod A →
    1494 < ∑ p ∈ A.offDiag,
      #(((A.powersetCard 3).image fun P => 2 * p.1 + ∑ x ∈ P, x) ∩
        ((A.powersetCard 3).image fun P => 2 * p.2 + ∑ x ∈ P, x)) →
    381 ≤ #(A + A + A + A + A)

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R1_H1_R1
