import OMAReductions.R_oeis_a048161_R1

namespace OMA.R_oeis_a048161_R1_H2_R1

/-- Certified witness `p = 1361` (`(1361^2 + 1) / 2 = 926161`) and division-free `2k + 1` parameterization. -/
def H1 : Prop :=
  (∃ p : ℕ, 1361 ≤ p ∧ p.Prime ∧ Odd p ∧ ((p ^ 2 + 1) / 2).Prime) ∧
  (∀ k : ℕ, Odd (2 * k + 1) ∧ ((2 * k + 1) ^ 2 + 1) / 2 = 2 * k ^ 2 + 2 * k + 1)

/-- Division-free tail above `1361`. -/
def H2 : Prop :=
  ∀ M : ℕ, 1361 ≤ M → ∃ k : ℕ, M < 2 * k + 1 ∧ (2 * k + 1).Prime ∧ (2 * k ^ 2 + 2 * k + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a048161_R1.H2 := by
  intro h1 h2 M _
  by_cases hM : M < 1361
  · obtain ⟨p, hp, h1p, hod, h2p⟩ := h1.1
    exact ⟨p, by omega, h1p, hod, h2p⟩
  · obtain ⟨k, hgt, hp1, hp2⟩ := h2 M (by omega)
    refine ⟨2 * k + 1, hgt, hp1, (h1.2 k).1, ?_⟩
    rwa [(h1.2 k).2]

end OMA.R_oeis_a048161_R1_H2_R1
