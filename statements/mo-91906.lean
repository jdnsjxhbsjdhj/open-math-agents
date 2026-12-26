import Mathlib

/-!
# Flexibility of the Reeb type fields of almost contact pairs

Source: https://mathoverflow.net/questions/91906

An almost contact pair is `(alpha, omega)` with `alpha` a nonvanishing 1-form and `omega` a 2-form,
not necessarily closed, that is nondegenerate on `ker alpha`.  Its field `R` is given by
`alpha R = 1`, `omega (R, .) = 0`.  The post asks whether this class of fields has any rigidity, and
whether on a closed manifold the pair can be deformed until the only minimal invariant sets of `R`
are nondegenerate periodic orbits.

Proved:
(1) in every finite dimensional real vector space an almost contact pair has exactly one vector `R`;
(2) flexibility in dimension 3, on the torus `T^3` (forms and fields on `R^3` periodic under `Z^3`):
    if `R_t` is any smooth homotopy of nowhere zero vector fields that starts at the field of a pair
    `(alpha, omega)`, then there is a smooth deformation of almost contact pairs that starts at
    `(alpha, omega)` and has `R_t` as its fields.  So the deformation problem for pairs is the
    deformation problem for nowhere zero vector fields, and there is no further rigidity;
(3) a positive example on the closed manifold `T^3`: the pair `(dz, dx dy)`, whose field is
    `d/dz` with all orbits periodic and degenerate, can be deformed to a pair with field
    `X = (sin 2 pi x, sin 2 pi y, 1)`.  The minimal invariant sets of `X` are exactly four circles,
    each is an orbit of period 1, and each is nondegenerate: a 1-periodic solution of the
    linearized equation along it is a constant multiple of `X`.

Caveats: (2) and (3) are proved for `T^3` only.  In (2) the manifold is parallelizable; other closed
manifolds and higher dimensions are not treated, and it is not proved that every homotopy class of
nowhere zero fields contains a field as in (3).
-/

namespace OMA.S_mo_91906

/-- An almost contact pair on a vector space: `ω` is alternating, `α` is not zero, and `ω` is
nondegenerate on the kernel of `α`. -/
def IsPair {V : Type} [AddCommGroup V] [Module ℝ V] (α : V →ₗ[ℝ] ℝ) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  (∀ v, ω v v = 0) ∧ α ≠ 0 ∧ ∀ u, α u = 0 → (∀ w, α w = 0 → ω u w = 0) → u = 0

/-- `R` is the vector determined by the pair. -/
def IsReeb {V : Type} [AddCommGroup V] [Module ℝ V] (α : V →ₗ[ℝ] ℝ) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (R : V) : Prop := α R = 1 ∧ ∀ w, ω R w = 0

/-- The universal cover of the torus. -/
abbrev E : Type := Fin 3 → ℝ

/-- The integer translation by `n`. -/
def shift (n : Fin 3 → ℤ) (p : E) : E := fun i => p i + n i

/-- A smooth family, parametrized by `ℝ`, of 1-forms on the torus. -/
def IsForm1 (α : ℝ → E → E →ₗ[ℝ] ℝ) : Prop :=
  (∀ u, ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × E => α x.1 x.2 u) ∧ ∀ t n p, α t (shift n p) = α t p

/-- A smooth family of bilinear forms on the torus. -/
def IsForm2 (ω : ℝ → E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Prop :=
  (∀ u w, ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × E => ω x.1 x.2 u w) ∧ ∀ t n p, ω t (shift n p) = ω t p

/-- A smooth family of vector fields on the torus. -/
def IsField (R : ℝ → E → E) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × E => R x.1 x.2) ∧ ∀ t n p, R t (shift n p) = R t p

/-- A smooth deformation of almost contact pairs on the torus with fields `R t`. -/
def IsDeformation (α : ℝ → E → E →ₗ[ℝ] ℝ) (ω : ℝ → E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R : ℝ → E → E) : Prop :=
  IsForm1 α ∧ IsForm2 ω ∧ ∀ t p, IsPair (α t p) (ω t p) ∧ IsReeb (α t p) (ω t p) (R t p)

/-- Integral curves. -/
def IsOrbit (X : E → E) (γ : ℝ → E) : Prop := ∀ t, HasDerivAt γ (X (γ t)) t

/-- Nonempty closed invariant subsets of the torus, as periodic subsets of the cover. -/
def IsInvariant (X : E → E) (S : Set E) : Prop :=
  S.Nonempty ∧ IsClosed S ∧ (∀ n p, p ∈ S → shift n p ∈ S) ∧
  (∀ p ∈ S, ∃ γ, IsOrbit X γ ∧ γ 0 = p) ∧ ∀ γ, IsOrbit X γ → γ 0 ∈ S → ∀ t, γ t ∈ S

/-- Minimal invariant sets. -/
def IsMinimalSet (X : E → E) (S : Set E) : Prop :=
  IsInvariant X S ∧ ∀ S', IsInvariant X S' → S' ⊆ S → S' = S

/-- The circle in the direction of `z` over the point `(a/2, b/2)`. -/
def circle (a b : Fin 2) : Set E :=
  {p | ∃ m n : ℤ, p 0 = m + (a : ℕ) / 2 ∧ p 1 = n + (b : ℕ) / 2}

/-- The final field of the example. -/
noncomputable def X (p : E) : E :=
  ![Real.sin (2 * Real.pi * p 0), Real.sin (2 * Real.pi * p 1), 1]

/-- The straight line through `p` in the direction of `z`. -/
def line (p : E) (t : ℝ) : E := ![p 0, p 1, p 2 + t]

theorem main :
    -- (1)
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (α : V →ₗ[ℝ] ℝ)
      (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ), IsPair α ω → ∃! R, IsReeb α ω R) ∧
    -- (2)
    (∀ (α₀ : E → E →ₗ[ℝ] ℝ) (ω₀ : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R : ℝ → E → E),
      IsDeformation (fun _ => α₀) (fun _ => ω₀) (fun _ => R 0) → IsField R → (∀ t p, R t p ≠ 0) →
      ∃ α ω, IsDeformation α ω R ∧ α 0 = α₀ ∧ ω 0 = ω₀) ∧
    -- (3)
    (∃ α ω R, IsDeformation α ω R ∧
      (∀ p u w, α 0 p u = u 2 ∧ ω 0 p u w = u 0 * w 1 - u 1 * w 0) ∧ R 1 = X ∧
      (∀ S, IsMinimalSet X S ↔ ∃ a b, S = circle a b) ∧
      ∀ a b, ∀ p ∈ circle a b, IsOrbit X (line p) ∧ line p 1 = shift ![0, 0, 1] (line p 0) ∧
        ∀ W : ℝ → E, (∀ t, HasDerivAt W (lineDeriv ℝ X (line p t) (W t)) t) → W 1 = W 0 →
          ∃ c : ℝ, ∀ t, W t = c • X (line p t)) := by
  sorry

end OMA.S_mo_91906
