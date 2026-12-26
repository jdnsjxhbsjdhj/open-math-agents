import Mathlib

/-!
# A compact balanced threefold on which the dd^c-lemma fails for (1,1)-forms

Source: https://mathoverflow.net/questions/443631

The post asks for compact balanced manifolds that do not satisfy the dd^c-lemma on (1,1)-forms. The theorem gives one.

A compact complex threefold M is presented as the quotient of V = C^3 by a group G of biholomorphic maps acting freely and properly
discontinuously with a compact set meeting every orbit. Smooth functions and differential forms on M are the same as smooth G-invariant
functions and forms on V, and the exterior derivative on M is the one of V (`extDeriv` of Mathlib).
-/

open Complex

namespace OMA.S_mo_443631

/-- The universal cover C^3. -/
abbrev V : Type := Fin 3 → ℂ

/-- Real n-forms on V. -/
abbrev Form (n : ℕ) : Type := V → V [⋀^Fin n]→L[ℝ] ℝ

/-- G acts on V by biholomorphic maps, freely, properly discontinuously and cocompactly, so V/G is a compact complex threefold. -/
structure IsCocompactDeckGroup (G : Subgroup (V ≃ₜ V)) : Prop where
  holomorphic : ∀ g ∈ G, Differentiable ℂ (g : V → V)
  free : ∀ g ∈ G, ∀ z : V, g z = z → g = 1
  properlyDiscontinuous : ∀ K : Set V, IsCompact K → {g : V ≃ₜ V | g ∈ G ∧ ((g '' K) ∩ K).Nonempty}.Finite
  cocompact : ∃ K : Set V, IsCompact K ∧ ∀ z : V, ∃ g ∈ G, g z ∈ K

/-- The n-form is invariant under pullback by G, that is, it is a form on V/G. -/
def Invariant (G : Subgroup (V ≃ₜ V)) {n : ℕ} (a : Form n) : Prop :=
  ∀ g ∈ G, ∀ z : V, (a (g z)).compContinuousLinearMap (fderiv ℝ (g : V → V) z) = a z

/-- A smooth form on V/G. -/
def IsFormOn (G : Subgroup (V ≃ₜ V)) {n : ℕ} (a : Form n) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) a ∧ Invariant G a

/-- A real 2-form of type (1,1): it is invariant under the complex structure. -/
def IsOneOne (a : Form 2) : Prop :=
  ∀ z v w, a z ![I • v, I • w] = a z ![v, w]

/-- The fundamental form of a Hermitian metric on V/G. -/
def IsHermitian (G : Subgroup (V ≃ₜ V)) (w : Form 2) : Prop :=
  IsFormOn G w ∧ IsOneOne w ∧ ∀ z v, v ≠ 0 → 0 < w z ![v, I • v]

/-- W is the 4-form w ∧ w. -/
def IsSquare (w : Form 2) (W : Form 4) : Prop :=
  ∀ z v0 v1 v2 v3, W z ![v0, v1, v2, v3] =
    2 * (w z ![v0, v1] * w z ![v2, v3] - w z ![v0, v2] * w z ![v1, v3] + w z ![v0, v3] * w z ![v1, v2])

/-- A Hermitian metric in complex dimension n = 3 is balanced when d(w^(n-1)) = d(w ∧ w) = 0. -/
def IsBalanced (G : Subgroup (V ≃ₜ V)) (w : Form 2) : Prop :=
  IsHermitian G w ∧ ∃ W : Form 4, IsSquare w W ∧ ContDiff ℝ (⊤ : ℕ∞) W ∧ ∀ z, extDeriv W z = 0

/-- The 1-form d^c u, whose value on v is -du(iv). -/
noncomputable def dc (u : V → ℝ) : Form 1 := fun z =>
  ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)
    (-(fderiv ℝ u z).comp ((I • ContinuousLinearMap.id ℂ V).restrictScalars ℝ))

/-- The dd^c-lemma for (1,1)-forms on V/G: every real d-exact (1,1)-form is dd^c of a smooth function. -/
def DDcLemmaOneOne (G : Subgroup (V ≃ₜ V)) : Prop :=
  ∀ e : Form 2, IsFormOn G e → IsOneOne e →
    (∃ a : Form 1, IsFormOn G a ∧ ∀ z, extDeriv a z = e z) →
    ∃ u : V → ℝ, ContDiff ℝ (⊤ : ℕ∞) u ∧ (∀ g ∈ G, ∀ z, u (g z) = u z) ∧ ∀ z, extDeriv (dc u) z = e z

/-- There is a compact complex threefold with a balanced metric on which the dd^c-lemma for (1,1)-forms fails. -/
theorem main :
    ∃ G : Subgroup (V ≃ₜ V), IsCocompactDeckGroup G ∧ (∃ w : Form 2, IsBalanced G w) ∧ ¬ DDcLemmaOneOne G := by
  sorry

end OMA.S_mo_443631
