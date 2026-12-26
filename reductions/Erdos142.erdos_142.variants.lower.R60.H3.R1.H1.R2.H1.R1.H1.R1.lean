import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2_H1_R1_H1_R1

open Erdos142

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ B : ℕ, ∀ d p : ℕ, (p + 1).Prime →
    2 ^ ((d + B) ^ B) ≤ p + 1 → ∀ A : Finset (ZMod (p + 1)), p + 1 < A.card * 2 ^ d →
    p + 1 < ((Finset.univ : Finset (ZMod (p + 1) × ZMod (p + 1))).filter
      (fun q => ∀ i : Fin k, q.1 + (i.val : ZMod (p + 1)) * q.2 ∈ A)).card

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ B : ℕ, ∀ d p : ℕ, (p + 1).Prime →
    2 ^ ((d + B) ^ B) ≤ p + 1 → ∀ A : Finset (ZMod (p + 1)), p + 1 < A.card * 2 ^ d →
    p + 1 < ((Finset.univ : Finset (ZMod (p + 1) × ZMod (p + 1))).filter
      (fun q => ∀ i : Fin k, q.1 + (i.val : ZMod (p + 1)) * q.2 ∈ A)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2_H1_R1_H1_R1
