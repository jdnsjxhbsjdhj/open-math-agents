import OMAReductions.R_mo_452005_R1

/-!
Split H1 at d = 300.
-/

namespace OMA.R_mo_452005_R1_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 300 → ∃ M : ℕ, ∀ N ≥ M, d * ((Finset.range N).filter fun k =>
    ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = 2 ^ (k + 1) ∧
      p ^ 2 ∣ 2 ^ (p - 1) - 1).card ≤ N

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → ∃ M : ℕ, ∀ N ≥ M, d * ((Finset.range N).filter fun k =>
    ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = 2 ^ (k + 1) ∧
      p ^ 2 ∣ 2 ^ (p - 1) - 1).card ≤ N

theorem main : H1 → H2 → OMA.R_mo_452005_R1.H1 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_mo_452005_R1_H1_R1
