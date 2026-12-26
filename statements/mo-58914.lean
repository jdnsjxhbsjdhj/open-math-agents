import Mathlib

namespace OMA.S_mo_58914

open Module End


/- Single valley massive Dirac symbol: momentum (p, q), mass c. -/
noncomputable def dirac (p q c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(c : ℂ), (p : ℂ) - Complex.I * q; (p : ℂ) + Complex.I * q, -(c : ℂ)]

theorem main :
    (∀ p q c : ℝ, (dirac p q c).IsHermitian ∧
      dirac p q c * dirac p q c = ((p ^ 2 + q ^ 2 + c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∀ E : ℂ, (dirac p q c - E • 1).det = E ^ 2 - (p ^ 2 + q ^ 2 + c ^ 2 : ℝ))) ∧
    (∀ (G V : Type) [AddCommGroup G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (H : G → End ℂ V) (Θ : V →ₛₗ[starRingEnd ℂ] V),
      (∀ v, Θ (Θ v) = -v) → (∀ k v, Θ (H k v) = H (-k) (Θ v)) →
      (∀ (k : G) (E : ℝ), finrank ℂ (eigenspace (H k) E) = finrank ℂ (eigenspace (H (-k)) E)) ∧
      (∀ (k : G), -k = k → ∀ E : ℝ, Even (finrank ℂ (eigenspace (H k) E)))) ∧
    Set.ncard {k : UnitAddCircle × UnitAddCircle | -k = k} = 4 := by
  sorry

end OMA.S_mo_58914
