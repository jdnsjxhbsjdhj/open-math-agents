import Mathlib

/- Monodromy of the quotient family. Downstairs monodromy psi satisfies psi to the n equals the upstairs Picard Lefschetz operator T, a product of transvections in mutually orthogonal vanishing cycles. Then psi factors uniquely into commuting parts: an operator S of order dividing n and the fractional Picard Lefschetz operator with coefficient 1 over n. The relation psi to the n equals T is the topological input and is assumed. -/
namespace OMA.S_mo_426155

theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (ι : Type) [Fintype ι]
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (v : ι → V) (ψ N : Module.End ℚ V) (n : ℕ), 0 < n →
    (∀ x y, B (v x) (v y) = 0) → (∀ a, N a = ∑ x, B (v x) a • v x) → ψ ^ n = 1 + N →
    N * N = 0 ∧ (ψ ^ n - 1) ^ 2 = 0 ∧
    ∃ S : Module.End ℚ V, S ^ n = 1 ∧ Commute S N ∧
      ψ = S * (1 + (n : ℚ)⁻¹ • N) ∧
      (∀ a, ψ a = S a + (n : ℚ)⁻¹ • ∑ x, B (v x) (S a) • v x) ∧
      ∀ S' : Module.End ℚ V, ψ = S' * (1 + (n : ℚ)⁻¹ • N) → S' = S := by
  sorry

end OMA.S_mo_426155
