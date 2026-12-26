import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R2

/-!
Split tail 1 ≤ gain at gain = 301.
-/

namespace OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R2_H2_R1

open Finset Filter

def H1 : Prop :=
  ∀ gain : ℕ, 1 ≤ gain → gain ≤ 301 → ∃ start : ℕ, ∀ k ≥ start, ∀ members : Finset ℕ, members.card = 2 ^ k →
    gain * k * (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors.card ≤ 2 ^ k →
    ∃ next ∈ Icc (k + 1) (k + 2), ∃ larger : Finset ℕ, larger.card = 2 ^ next ∧
      gain * next * (∏ pair ∈ larger.offDiag, (pair.1 + pair.2)).primeFactors.card ≤ 2 ^ next

def H2 : Prop :=
  ∀ gain : ℕ, 301 < gain → ∃ start : ℕ, ∀ k ≥ start, ∀ members : Finset ℕ, members.card = 2 ^ k →
    gain * k * (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors.card ≤ 2 ^ k →
    ∃ next ∈ Icc (k + 1) (k + 2), ∃ larger : Finset ℕ, larger.card = 2 ^ next ∧
      gain * next * (∏ pair ∈ larger.offDiag, (pair.1 + pair.2)).primeFactors.card ≤ 2 ^ next

theorem main : H1 → H2 → OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R2.H2 := by
  intro h1 h2 gain hlo
  by_cases hle : gain ≤ 301
  · exact h1 gain hlo hle
  · exact h2 gain (by omega)

end OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R2_H2_R1
