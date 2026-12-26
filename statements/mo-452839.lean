import Mathlib

/-!
Source: https://mathoverflow.net/questions/452839
Credit: @Kay0k1

Linear-algebraic compatibility lemma for symplectic complex structures on
a tangent space (V, omega): if phi intertwines J0 and J1 and preserves omega,
then phi is an isometry of the induced metrics g_J(u, v) = omega(u, J v), and
J0 preserves omega.
-/

namespace OMA.S_mo_452839

def inducedMetric {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V) (u v : V) : ℝ :=
  ω u (J v)

theorem main :
  ∀ {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ), (∀ u v : V, ω u v = -ω v u) →
    ∀ (J₀ J₁ φ : V →ₗ[ℝ] V),
    (∀ u : V, J₀ (J₀ u) = -u) →
    (∀ u v : V, inducedMetric ω J₀ u v = inducedMetric ω J₀ v u) →
    (∀ u : V, φ (J₀ u) = J₁ (φ u)) →
    (∀ u v : V, ω (φ u) (φ v) = ω u v) →
    (∀ u v : V, inducedMetric ω J₁ (φ u) (φ v) = inducedMetric ω J₀ u v) ∧
    (∀ u v : V, ω (J₀ u) (J₀ v) = ω u v) := by
  sorry

end OMA.S_mo_452839
