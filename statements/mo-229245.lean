import Mathlib

/-!
# Twistor lines of a flat hyperkaehler quotient have normal bundle O(1)^d

Source: https://mathoverflow.net/questions/229245

The question asks for a direct explanation of why the relative tangent bundle of a real section of the
Deligne-Hitchin twistor space is O(1)^d. The theorem proves this for the finite dimensional model of
Hitchin's construction: a hyperkaehler quotient of a flat quaternionic vector space.

V is the flat space, i is the first complex structure, J the second (conjugate linear, J^2 = -1, antiunitary).
K is the tangent space at a point of the zero level set to the orbit of the compact group. The level set
condition says that K, iK, JK and iJK are mutually orthogonal. At the twistor point [s : t] the fiber of the
relative tangent bundle is (tangent of the complex level set) modulo (tangent of the complex orbit), and the
sections of O(1) tensor V are s a + t J a. The space H of vectors orthogonal to K, iK, JK, iJK trivialises
all fibers at once through these sections, which are linear in (s, t).
-/

namespace OMA.S_mo_229245

open scoped ComplexConjugate InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The moving direction of the gauge element with infinitesimal action k, at the twistor point [s : t]. -/
def gen (J : V →ₛₗ[starRingEnd ℂ] V) (s t : ℂ) (k : V) : V := s • k + t • J k

/-- The tangent space of the complex moment map level set at [s : t]:
the holomorphic symplectic pairing of w with every gauge direction vanishes. -/
def levelTangent (J : V →ₛₗ[starRingEnd ℂ] V) (K : Set V) (s t : ℂ) : Set V :=
  {w | ∀ k ∈ K, ⟪J (gen J s t k), w⟫_ℂ = 0}

/-- The tangent space of the complexified gauge orbit at [s : t]. -/
def orbitTangent (J : V →ₛₗ[starRingEnd ℂ] V) (K : Set V) (s t : ℂ) : Submodule ℂ V :=
  Submodule.span ℂ (gen J s t '' K)

/-- The hyperkaehler tangent space: orthogonal to K, iK, JK and iJK. -/
def harmonic (J : V →ₛₗ[starRingEnd ℂ] V) (K : Set V) : Set V :=
  {a | ∀ k ∈ K, ⟪k, a⟫_ℂ = 0 ∧ ⟪J k, a⟫_ℂ = 0}

theorem main : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (J : V →ₛₗ[starRingEnd ℂ] V),
    (∀ v, J (J v) = -v) →
    (∀ x y, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) →
    ∀ K : Submodule ℝ V,
    (∀ k ∈ K, ∀ l ∈ K, (⟪k, l⟫_ℂ).im = 0) →
    (∀ k ∈ K, ∀ l ∈ K, ⟪J k, l⟫_ℂ = 0) →
    ∀ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) →
      -- the gauge orbit is tangent to the level set, so the fiber is defined
      (↑(orbitTangent J (K : Set V) s t) ⊆ levelTangent J (K : Set V) s t) ∧
      -- the sections s a + t J a with a in H lie in the level set tangent
      (∀ a ∈ harmonic J (K : Set V), gen J s t a ∈ levelTangent J (K : Set V) s t) ∧
      -- evaluation of these sections is a bijection from H onto the fiber
      (∀ w ∈ levelTangent J (K : Set V) s t,
        ∃! a, a ∈ harmonic J (K : Set V) ∧ w - gen J s t a ∈ orbitTangent J (K : Set V) s t) := by
  sorry

end OMA.S_mo_229245
