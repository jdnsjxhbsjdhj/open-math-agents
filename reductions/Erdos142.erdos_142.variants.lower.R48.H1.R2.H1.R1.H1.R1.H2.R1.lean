import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1_H1_R1_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ p n k : ℕ, p ≤ 300 → p.Prime → n ≤ p → 3 ≤ k → ∀ B : Finset (ZMod p),
    (∀ xy ∈ B.offDiag, ¬ ∀ i : Fin k,
      xy.1 + (i.val : ZMod p) * (xy.2 - xy.1) ∈ B) →
    ∃ A ⊆ Finset.range n, n * B.card ≤ p * A.card ∧
      ∀ a d : ℕ, 0 < d → ¬ ∀ i : Fin k, a + i.val * d ∈ A

def H2 : Prop :=
  ∀ p n k : ℕ, 300 < p → p.Prime → n ≤ p → 3 ≤ k → ∀ B : Finset (ZMod p),
    (∀ xy ∈ B.offDiag, ¬ ∀ i : Fin k,
      xy.1 + (i.val : ZMod p) * (xy.2 - xy.1) ∈ B) →
    ∃ A ⊆ Finset.range n, n * B.card ≤ p * A.card ∧
      ∀ a d : ℕ, 0 < d → ¬ ∀ i : Fin k, a + i.val * d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 p n k
  by_cases h : p ≤ 300
  · exact h1 p n k h
  · exact h2 p n k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1_H1_R1_H2_R1
