import OMAReductions.R_oeis_a294925_R1

namespace OMA.R_oeis_a294925_R1_H2_R1

/-- Simultaneous prime values certified across all even squarefree bases `0 < B ≤ 34`. -/
def H1 : Prop :=
  ∀ B : ℕ, 0 < B → B ≤ 34 → 2 ∣ B → Squarefree B →
    (∀ l : ℕ, l.Prime → ∃ t : ZMod l, t ≠ 0 ∧ t + B ≠ 0 ∧
      ∀ p : ℕ, p.Prime → p ∣ B → (p : ZMod l) + ((B / p : ℕ) : ZMod l) * t ≠ 0) →
    ∃ q : ℕ, q.Prime ∧ (q + B).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ B → (p + (B / p) * q).Prime

/-- Remaining even squarefree bases `34 < B`. -/
def H2 : Prop :=
  ∀ B : ℕ, 34 < B → 2 ∣ B → Squarefree B →
    (∀ l : ℕ, l.Prime → ∃ t : ZMod l, t ≠ 0 ∧ t + B ≠ 0 ∧
      ∀ p : ℕ, p.Prime → p ∣ B → (p : ZMod l) + ((B / p : ℕ) : ZMod l) * t ≠ 0) →
    ∃ q : ℕ, q.Prime ∧ (q + B).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ B → (p + (B / p) * q).Prime

theorem main : H1 → H2 → OMA.R_oeis_a294925_R1.H2 := by
  intro h1 h2 B hB evenB sf hadm
  by_cases hle : B ≤ 34
  · exact h1 B hB hle evenB sf hadm
  · exact h2 B (by omega) evenB sf hadm

end OMA.R_oeis_a294925_R1_H2_R1
