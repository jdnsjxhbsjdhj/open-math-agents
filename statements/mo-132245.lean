import Mathlib

/- Local structure near a closed geodesic whose neighbours are closed. Take a smooth metric G in
   a coordinate space and a smooth one parameter family of geodesics c s, all closed with the
   parameter normalised to period one. Then every member of the family has the same constant
   speed, hence the same length. -/
namespace OMA.S_mo_132245

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def vel (c : ℝ → ℝ → E) (s t : ℝ) : E := deriv (c s) t

/-- Euler Lagrange form of the geodesic equation for the energy G x v v. -/
def IsGeodesic (G : E → E →L[ℝ] E →L[ℝ] ℝ) (x : ℝ → E) : Prop :=
  ∀ (t : ℝ) (h : E),
    HasDerivAt (fun τ => 2 * G (x τ) (deriv x τ) h)
      (fderiv ℝ G (x t) h (deriv x t) (deriv x t)) t

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ → ℝ → E),
    ContDiff ℝ (⊤ : ℕ∞) G →
    (∀ x v w, G x v w = G x w v) →
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => c p.1 p.2) →
    (∀ s t, c s (t + 1) = c s t) →
    (∀ s, IsGeodesic G (c s)) →
    ∀ s₁ t₁ s₂ t₂ : ℝ,
      G (c s₁ t₁) (vel c s₁ t₁) (vel c s₁ t₁) = G (c s₂ t₂) (vel c s₂ t₂) (vel c s₂ t₂) := by
  sorry

end OMA.S_mo_132245
