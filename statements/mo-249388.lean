import Mathlib

/-!
# Neighbourhoods of a singular Legendrian with convex boundary

Source: https://mathoverflow.net/questions/249388

The post asks whether a (possibly singular) Legendrian with a neighbourhood W has a smaller
neighbourhood U whose boundary is a smooth convex hypersurface, that is, a hypersurface transverse to a
contact vector field.  The statement `main` gives a positive answer for the explicit singular example
of the post and for the smooth model described in the post.

1. In R^3 with contact form dz - y dx, let L be the union of the line (t,0,0) and of the half-parabola
   arc (t,t,t^2/2), t < 0.  Every open W containing L contains an open U containing L whose boundary
   is a smooth hypersurface transverse to a contact vector field.  Moreover U is star-shaped for the
   contact dilations (x,y,z) -> (s x, s y, s^2 z), 0 <= s <= 1.
2. In the one-jet space of R^n with contact form dz - sum y_i dx_i, the tube z^2 + |y|^2 < r about the
   zero section has smooth convex boundary for every r > 0, and if W is an open neighbourhood of the
   zero section invariant under the integer translations in x (a neighbourhood of the zero section in
   the one-jet space of the n-torus), then W contains such a tube.

Scope.  General Legendrians and general stratified singular Legendrians are not treated; the
reduction of a smooth closed Legendrian to its one-jet space is not formalized.
-/

namespace OMA.S_mo_249388

open scoped ContDiff

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Lie derivative of the one-form `α` along the vector field `X`, at `p`, evaluated on `v`. -/
noncomputable def lieForm (α : E → E →L[ℝ] ℝ) (X : E → E) (p v : E) : ℝ :=
  fderiv ℝ α p (X p) v + α p (fderiv ℝ X p v)

/-- `X` is a contact vector field for `ker α`: smooth, with Lie derivative of `α` a multiple of `α`. -/
def IsContactField (α : E → E →L[ℝ] ℝ) (X : E → E) : Prop :=
  ContDiff ℝ ∞ X ∧ ∃ f : E → ℝ, ∀ p v, lieForm α X p v = f p * α p v

/-- The boundary of `U` is a smooth hypersurface, cut out by a smooth function `Φ` with nonzero
differential along it, and it is transverse to a contact vector field (pointing out of `U`). -/
def HasSmoothConvexBoundary (α : E → E →L[ℝ] ℝ) (U : Set E) : Prop :=
  ∃ (X : E → E) (Φ : E → ℝ), IsContactField α X ∧ ContDiff ℝ ∞ Φ ∧ U = {p | Φ p < 1} ∧
    frontier U = {p | Φ p = 1} ∧ ∀ p ∈ frontier U, 0 < fderiv ℝ Φ p (X p)

end General

/-- The contact form `dz - y dx` on `R^3`. -/
noncomputable def α₃ (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    - p.2.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

/-- The singular Legendrian of the post. -/
def Λ : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ t : ℝ, p = (t, 0, 0)} ∪ {p | ∃ t : ℝ, t < 0 ∧ p = (t, t, t ^ 2 / 2)}

/-- The one-jet space of `R^n`, with coordinates `(x, y, z)`. -/
abbrev Jet (n : ℕ) : Type := (Fin n → ℝ) × (Fin n → ℝ) × ℝ

/-- The contact form `dz - sum y_i dx_i`. -/
noncomputable def αJ (n : ℕ) (p : Jet n) : Jet n →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))
    - ∑ i, p.2.1 i • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))

/-- The tube of the post around the zero section. -/
def tube (n : ℕ) (r : ℝ) : Set (Jet n) := {p | p.2.2 ^ 2 + ∑ i, p.2.1 i ^ 2 < r}

theorem main :
    (∀ W : Set (ℝ × ℝ × ℝ), IsOpen W → Λ ⊆ W →
      ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ Λ ⊆ U ∧ U ⊆ W ∧ HasSmoothConvexBoundary α₃ U ∧
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ p ∈ U, (s * p.1, s * p.2.1, s ^ 2 * p.2.2) ∈ U) ∧
    (∀ (n : ℕ) (r : ℝ), 0 < r → HasSmoothConvexBoundary (αJ n) (tube n r)) ∧
    (∀ (n : ℕ) (W : Set (Jet n)), IsOpen W → (∀ x, ((x, 0, 0) : Jet n) ∈ W) →
      (∀ (k : Fin n → ℤ) (p : Jet n), p ∈ W → (p.1 + (fun i => (k i : ℝ)), p.2) ∈ W) →
      ∃ r : ℝ, 0 < r ∧ tube n r ⊆ W) := by
  sorry

end OMA.S_mo_249388
