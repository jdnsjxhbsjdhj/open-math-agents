import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R2_H1_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R2_H1_R1_H2_R1

open Pell Pell.Solution₁

def H1 : Prop :=
  ∀ (d : ℕ), d ≤ 300 → Squarefree d → (∀ p : ℕ, p.Prime → p ∣ d → p < 101) →
    ∀ (u : Solution₁ (d : ℤ)), IsFundamental u → ∀ k ≤ 1100,
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ (u^k).y → p < 101) →
      ∀ n : ℕ, (u^k).x = 2*(n : ℤ)-1 → 225 < n →
        ∃ p : ℕ, p.Prime ∧ p ∣ n*(n-1) ∧ ¬ p.factorial ∣ n*(n-1)

def H2 : Prop :=
  ∀ (d : ℕ), 300 < d → Squarefree d → (∀ p : ℕ, p.Prime → p ∣ d → p < 101) →
    ∀ (u : Solution₁ (d : ℤ)), IsFundamental u → ∀ k ≤ 1100,
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ (u^k).y → p < 101) →
      ∀ n : ℕ, (u^k).x = 2*(n : ℤ)-1 → 225 < n →
        ∃ p : ℕ, p.Prime ∧ p ∣ n*(n-1) ∧ ¬ p.factorial ∣ n*(n-1)

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R2_H1_R1_H2_R1
