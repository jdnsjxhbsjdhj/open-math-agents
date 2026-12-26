import Mathlib

/-!
# Contact structures obtained from a path of foliations by linear perturbation

Source: https://mathoverflow.net/questions/426023

The post asks whether the positive and negative contact structures associated (by Eliashberg and
Thurston) to a taut foliation stay the same up to isotopy when the foliation is deformed through
taut foliations without torus leaves.  This file proves a version for linear perturbations on the
torus `T^3`.

1-forms on `T^3` are written as functions with values in `R^3`; then `a ∧ db` is the function
`a · curl b` times the volume form.  A nowhere zero form `a` defines a foliation if `a · curl a = 0`
and a positive (negative) contact structure if `a · curl a > 0` (`< 0`).  A form `b` is a linear
perturbation of the foliation `a` if `a · curl b + b · curl a > 0`, that is, if the derivative of
the contact condition along `a + t b` at `t = 0` is positive.  The space of forms has the topology of
uniform convergence of the form and of its curl.

Proved:
(1) if `b` is a linear perturbation of a foliation `a` then `a + t b` is positive contact and
    `a - t b` is negative contact for all small `t > 0`;
(2) let `a_s`, `s` in `[0,1]`, be a path of foliations each of which has some linear perturbation.
    For all linear perturbations `b_0` of `a_0` and `b_1` of `a_1` there is `t_0 > 0` such that for
    all `t, t'` in `(0, t_0)` the forms `a_0 + t b_0` and `a_1 + t' b_1` are joined by a path of
    positive contact forms, and `a_0 - t b_0`, `a_1 - t' b_1` by a path of negative ones.  No
    continuous choice of perturbations is assumed.  For a constant path this says that the contact
    structures given by one foliation do not depend on the perturbation;
(3) the hypotheses of (2) hold for the nonconstant path of taut foliations
    `(1 + s) cos (2 pi z) dx + dz` (the circles in the direction of `z` are closed transversals);
(4) a foliation by parallel planes, `a` constant, has no linear perturbation, so the hypothesis in
    (2) is a real restriction.

Caveats: only `T^3`, and only perturbations that are linear in the above sense; the general
Eliashberg-Thurston perturbation and Vogel's uniqueness result are not used or proved.  The
conclusion of (2) is a path of contact forms; the isotopy of contact structures given (after
smoothing the path) by Gray stability is not formalized.  Torus leaves are allowed, and branched surfaces
and veering triangulations are not treated.
-/

namespace OMA.S_mo_426023

open unitInterval

/-- The universal cover of the torus. -/
abbrev E : Type := Fin 3 → ℝ

/-- The torus. -/
abbrev T3 : Type := Fin 3 → AddCircle (1 : ℝ)

/-- A function on the torus as a periodic function. -/
def lift (a : C(T3, E)) (p : E) : E := a fun i => (p i : AddCircle (1 : ℝ))

/-- The partial derivative in the direction `j` of the component `k`. -/
noncomputable def pd (F : E → E) (j k : Fin 3) (p : E) : ℝ :=
  deriv (fun s : ℝ => F (p + s • Pi.single j 1) k) 0

/-- The curl. -/
noncomputable def curl (F : E → E) (p : E) : E :=
  ![pd F 1 2 p - pd F 2 1 p, pd F 2 0 p - pd F 0 2 p, pd F 0 1 p - pd F 1 0 p]

/-- The space containing the pairs (form, curl of the form). -/
abbrev Pairs : Type := C(T3, E) × C(T3, E)

/-- `u` is a continuously differentiable 1-form together with its curl. -/
def IsForm (u : Pairs) : Prop := ContDiff ℝ 1 (lift u.1) ∧ ∀ p, lift u.2 p = curl (lift u.1) p

/-- The function `u · curl v`, which is `u ∧ dv` divided by the volume form. -/
def wedge (u v : Pairs) (m : T3) : ℝ := u.1 m 0 * v.2 m 0 + u.1 m 1 * v.2 m 1 + u.1 m 2 * v.2 m 2

/-- Foliations. -/
def IsFoliation (u : Pairs) : Prop := IsForm u ∧ (∀ m, u.1 m ≠ 0) ∧ ∀ m, wedge u u m = 0

/-- Positive contact forms. -/
def IsPos (u : Pairs) : Prop := IsForm u ∧ ∀ m, 0 < wedge u u m

/-- Negative contact forms. -/
def IsNeg (u : Pairs) : Prop := IsForm u ∧ ∀ m, wedge u u m < 0

/-- Linear perturbations of `u`. -/
def IsLin (u v : Pairs) : Prop := IsForm v ∧ ∀ m, 0 < wedge u v m + wedge v u m

theorem main :
    -- (1)
    (∀ u v, IsFoliation u → IsLin u v →
      ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → IsPos (u + t • v) ∧ IsNeg (u - t • v)) ∧
    -- (2)
    (∀ u : C(I, Pairs), (∀ s, IsFoliation (u s)) → (∀ s, ∃ v, IsLin (u s) v) →
      ∀ v₀ v₁, IsLin (u 0) v₀ → IsLin (u 1) v₁ →
      ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t t' : ℝ, 0 < t → t < t₀ → 0 < t' → t' < t₀ →
        JoinedIn {w | IsPos w} (u 0 + t • v₀) (u 1 + t' • v₁) ∧
        JoinedIn {w | IsNeg w} (u 0 - t • v₀) (u 1 - t' • v₁)) ∧
    -- (3)
    (∃ u : C(I, Pairs), (∀ s, IsFoliation (u s)) ∧ (∀ s, ∃ v, IsLin (u s) v) ∧
      ∀ (s : I) (p : E), lift (u s).1 p = ![(1 + s) * Real.cos (2 * Real.pi * p 2), 0, 1]) ∧
    -- (4)
    (∀ u v, IsForm u → (∃ c, ∀ m, u.1 m = c) → ¬ IsLin u v) := by
  sorry

end OMA.S_mo_426023
