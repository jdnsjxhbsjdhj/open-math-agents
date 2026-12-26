import OMAReductions.R_wpc_morton_silverman_R1_H2_R1_H2_R1

/-!
Split H1 at d = 300.
-/

namespace OMA.R_wpc_morton_silverman_R1_H2_R1_H2_R1_H1_R1

open OMA.S_wpc_morton_silverman
open Polynomial

def H1 : Prop :=
  ∀ d D : ℕ, d ≤ 300 → 2 ≤ d → 2 ≤ D → ∃ L : ℕ,
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = D →
      ∀ p q : K[X], IsCoprime p q → max p.natDegree q.natDegree = d → q.natDegree = 0 →
        ∀ a : K, IsPreperiodic (act p q) (some a) →
          ∃ k : ℕ, 0 < k ∧ (act p q)^[k] ((act p q)^[L] (some a)) = (act p q)^[L] (some a)

def H2 : Prop :=
  ∀ d D : ℕ, 300 < d → 2 ≤ d → 2 ≤ D → ∃ L : ℕ,
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = D →
      ∀ p q : K[X], IsCoprime p q → max p.natDegree q.natDegree = d → q.natDegree = 0 →
        ∀ a : K, IsPreperiodic (act p q) (some a) →
          ∃ k : ℕ, 0 < k ∧ (act p q)^[k] ((act p q)^[L] (some a)) = (act p q)^[L] (some a)

theorem main : H1 → H2 → OMA.R_wpc_morton_silverman_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d D
  by_cases hle : d ≤ 300
  · exact h1 d D hle
  · exact h2 d D (by omega)

end OMA.R_wpc_morton_silverman_R1_H2_R1_H2_R1_H1_R1
