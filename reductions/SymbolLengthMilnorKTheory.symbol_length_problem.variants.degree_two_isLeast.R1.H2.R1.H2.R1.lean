import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1_H2_R1_H2_R1

open MilnorK

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 7 ≤ p →
    ∀ a b c d : (MvRatFunc (Fin 2) ℂ)ˣ,
      (∀ i j : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → ∀ u, a ^ i * b ^ j ≠ u ^ p) →
      (∀ i j : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → ∀ u, c ^ i * d ^ j ≠ u ^ p) →
      (∀ i j k l : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → (¬ p ∣ k ∨ ¬ p ∣ l) →
        ∀ u, c ^ k * d ^ l ≠ a ^ i * b ^ j * u ^ p) →
      ∃ e f : (MvRatFunc (Fin 2) ℂ)ˣ, symbol p ![a, b] + symbol p ![c, d] = symbol p ![e, f]

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 7 ≤ p →
    ∀ a b c d : (MvRatFunc (Fin 2) ℂ)ˣ,
      (∀ i j : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → ∀ u, a ^ i * b ^ j ≠ u ^ p) →
      (∀ i j : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → ∀ u, c ^ i * d ^ j ≠ u ^ p) →
      (∀ i j k l : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → (¬ p ∣ k ∨ ¬ p ∣ l) →
        ∀ u, c ^ k * d ^ l ≠ a ^ i * b ^ j * u ^ p) →
      ∃ e f : (MvRatFunc (Fin 2) ℂ)ˣ, symbol p ![a, b] + symbol p ![c, d] = symbol p ![e, f]

theorem main : H1 → H2 → OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1_H2_R1_H2_R1
