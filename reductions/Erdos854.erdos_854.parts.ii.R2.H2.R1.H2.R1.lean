import OMAReductions.R_Erdos854_erdos_854_parts_ii_R2_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos854_erdos_854_parts_ii_R2_H2_R1_H2_R1

open Filter Erdos854

def H1 : Prop :=
  ∀ k d : ℕ, k ≤ 300 → 2 < d → ∀ g : ℕ → ℕ,
    (∀ p ∈ (kthPrimorial k).primeFactors, g p ≠ 0 ∧ g p ≠ d % p ∧ g p < p) →
    (∀ x, 0 < x → x < d → ∃ p ∈ (kthPrimorial k).primeFactors, g p = x % p) →
    d ∈ gapSet (kthPrimorial k)

def H2 : Prop :=
  ∀ k d : ℕ, 300 < k → 2 < d → ∀ g : ℕ → ℕ,
    (∀ p ∈ (kthPrimorial k).primeFactors, g p ≠ 0 ∧ g p ≠ d % p ∧ g p < p) →
    (∀ x, 0 < x → x < d → ∃ p ∈ (kthPrimorial k).primeFactors, g p = x % p) →
    d ∈ gapSet (kthPrimorial k)

theorem main : H1 → H2 → OMA.R_Erdos854_erdos_854_parts_ii_R2_H2_R1.H2 := by
  intro h1 h2 k d
  by_cases hle : k ≤ 300
  · exact h1 k d hle
  · exact h2 k d (by omega)

end OMA.R_Erdos854_erdos_854_parts_ii_R2_H2_R1_H2_R1
