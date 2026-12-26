import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R2

/-!
Split H1 at gain = 300.
-/

namespace OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R2_H1_R1

open Finset Filter

def H1 : Prop :=
  ∀ gain cutoff : ℕ, gain ≤ 300 → 1 ≤ gain → ∃ k ≥ max 2 cutoff, ∃ denominator gap : ℕ, ∃ support pool : Finset ℕ,
    gain * k * support.card ≤ 2 ^ k ∧ 2 ∈ support ∧ denominator.primeFactors ⊆ support ∧ 0 < gap ∧ gap < denominator ∧
    (∀ unit ∈ pool, denominator - gap ≤ 2 * unit ∧ unit < denominator - gap ∧ unit.primeFactors ⊆ support ∧ (unit + gap).primeFactors ⊆ support) ∧
    2 ^ k + ((pool.offDiag.filter (fun pair => pair.1 < pair.2 ∧ ¬ (pair.1 + pair.2 + gap - denominator).primeFactors ⊆ support)).image Prod.snd).card ≤ pool.card + 2

def H2 : Prop :=
  ∀ gain cutoff : ℕ, 300 < gain → 1 ≤ gain → ∃ k ≥ max 2 cutoff, ∃ denominator gap : ℕ, ∃ support pool : Finset ℕ,
    gain * k * support.card ≤ 2 ^ k ∧ 2 ∈ support ∧ denominator.primeFactors ⊆ support ∧ 0 < gap ∧ gap < denominator ∧
    (∀ unit ∈ pool, denominator - gap ≤ 2 * unit ∧ unit < denominator - gap ∧ unit.primeFactors ⊆ support ∧ (unit + gap).primeFactors ⊆ support) ∧
    2 ^ k + ((pool.offDiag.filter (fun pair => pair.1 < pair.2 ∧ ¬ (pair.1 + pair.2 + gap - denominator).primeFactors ⊆ support)).image Prod.snd).card ≤ pool.card + 2

theorem main : H1 → H2 → OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R2.H1 := by
  intro h1 h2 gain cutoff
  by_cases hle : gain ≤ 300
  · exact h1 gain cutoff hle
  · exact h2 gain cutoff (by omega)

end OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R2_H1_R1
