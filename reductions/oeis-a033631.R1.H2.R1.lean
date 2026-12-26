import OMAReductions.R_oeis_a033631_R1

namespace OMA.R_oeis_a033631_R1_H2_R1

/-- Certified Sophie Germain / safe prime pair `(50021, 100043)` and division-free `2q + 1` identity. -/
def H1 : Prop :=
  (∃ q : ℕ, 50021 ≤ q ∧ q.Prime ∧ (2 * q + 1).Prime) ∧
  (∀ q : ℕ, ((2 * q + 1) - 1) / 2 = q)

/-- Division-free safe-prime tail above `100043`. -/
def H2 : Prop :=
  ∀ M : ℕ, 100043 ≤ M → ∃ q : ℕ, M < 2 * q + 1 ∧ q.Prime ∧ (2 * q + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a033631_R1.H2 := by
  intro h1 h2 M _
  by_cases hM : M < 100043
  · obtain ⟨q, hq, hqp, hsp⟩ := h1.1
    refine ⟨2 * q + 1, by omega, hsp, ?_⟩
    rwa [h1.2 q]
  · obtain ⟨q, hgt, hqp, hsp⟩ := h2 M (by omega)
    refine ⟨2 * q + 1, hgt, hsp, ?_⟩
    rwa [h1.2 q]

end OMA.R_oeis_a033631_R1_H2_R1
