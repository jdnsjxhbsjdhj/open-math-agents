import Mathlib

/-!
# Largest function spaces closed under multiplication and singular integrals

Source: https://mathoverflow.net/questions/495139
Credit: @treybeathard-jpg

The plane supplies a counterexample to the existence of a greatest space in
general. We use the Banach function algebra interpretation, with real bounded
measurable functions and local membership tested by smooth compact cutoffs.
The Hessian is imposed by distributional testing, with the classical mixed
entry off the source support. The common nonzero normalization of the
logarithmic fundamental solution is immaterial by linearity.

The stronger assertions apply to any admissible baseline with bounded
multiplication and local cutoff-power bounds, which include the indicated
inhomogeneous logarithmic Besov intersection. The latter bounds follow from
the continuous inclusion of bounded Lipschitz functions in this intersection
and the product rule on the support of a cutoff. The baseline is uniformly
continuous by absolute uniform convergence of its dyadic pieces. For the
algebra property, the comparable-frequency part is bounded in both norms by
a constant times the sum over j of (1+j) times the product of the two dyadic
norms, and each paraproduct is bounded by the low-frequency supremum norm
times the corresponding norm of the high-frequency factor. Splitting the
Hessian Fourier multiplier into a smooth high-frequency piece and a compact
low-frequency piece gives the stated local Hessian condition on compact
sources. The high-frequency annular kernels have uniformly bounded L¹ norms.
The low-frequency convolution is smooth with bounded derivatives.
-/

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace OMA.S_mo_495139

abbrev Bdd (D : Type) := lp (fun _ : D => ℝ) ∞

structure FunctionSpace (D : Type) where
  E : Type
  [normed : NormedAddCommGroup E]
  [realSpace : NormedSpace ℝ E]
  [complete : CompleteSpace E]
  embed : E →L[ℝ] Bdd D
  injective : Function.Injective embed
  const_mem : (1 : Bdd D) ∈ Set.range embed
  mul_mem : ∀ a b, embed a * embed b ∈ Set.range embed

instance {D : Type} (X : FunctionSpace D) : NormedAddCommGroup X.E := X.normed
instance {D : Type} (X : FunctionSpace D) : NormedSpace ℝ X.E := X.realSpace
instance {D : Type} (X : FunctionSpace D) : CompleteSpace X.E := X.complete

def FunctionSpace.carrier {D : Type} (X : FunctionSpace D) : Set (Bdd D) :=
  Set.range X.embed

def FunctionSpace.BoundedProduct {D : Type} (X : FunctionSpace D) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : X.E, ∃ c : X.E,
    X.embed c = X.embed a * X.embed b ∧ ‖c‖ ≤ C * ‖a‖ * ‖b‖

noncomputable def logKernel (x y : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2)

noncomputable def mixedKernel (x y : ℝ) : ℝ :=
  -4 * x * y / (x ^ 2 + y ^ 2) ^ 2

abbrev Plane := ℝ × ℝ

def Cutoff (f : Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f

noncomputable def potential (f : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ y, logKernel (x.1 - y.1) (x.2 - y.2) * f y

noncomputable def partialDeriv (i : Bool) (f : Plane → ℝ) (x : Plane) : ℝ :=
  if i then deriv (fun z => f (x.1, z)) x.2 else deriv (fun z => f (z, x.2)) x.1

noncomputable def exteriorMixed (f : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ s : ℝ, ∫ t : ℝ, mixedKernel (x.1 - s) (x.2 - t) * f (s, t)

/-- The Hessian of the logarithmic potential is given locally by members of the algebra.
The usual factor 1/(4π) may be removed by linearity. We use the classical representative
for the mixed derivative outside the closed support of a source. -/
def Admissible (X : FunctionSpace Plane) : Prop :=
  (∀ f ∈ X.carrier, Measurable (f : Plane → ℝ)) ∧
  ∀ f ∈ X.carrier, HasCompactSupport (f : Plane → ℝ) →
    ∀ (χ : Plane → ℝ), Cutoff χ → ∀ i j : Bool,
      ∃ h ∈ X.carrier,
        (∀ φ : Plane → ℝ, Cutoff φ →
          (∫ x, h x * φ x) =
          ∫ x, potential f x * partialDeriv i (partialDeriv j (χ * φ)) x) ∧
        (i = false → j = true → ∀ x ∉ tsupport (f : Plane → ℝ),
          h x = χ x * exteriorMixed f x)

def SmoothPowerControl (X : FunctionSpace Plane) : Prop :=
  ∀ g : Bdd Plane, ContDiff ℝ ∞ (g : Plane → ℝ) → ‖g‖ ≤ 1 →
    ∀ χ : Bdd Plane, Cutoff χ → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∃ b : X.E,
      X.embed b = χ * g ^ n ∧ ‖b‖ ≤ C * ((n : ℝ) + 1)

theorem main :
    (¬ ∃ X : FunctionSpace Plane, Admissible X ∧
      ∀ Y : FunctionSpace Plane, Admissible Y → Y.carrier ⊆ X.carrier) ∧
    (∀ X : FunctionSpace Plane, Admissible X → X.BoundedProduct → SmoothPowerControl X →
      ¬ ∃ W : FunctionSpace Plane, Admissible W ∧ X.carrier ⊆ W.carrier ∧
        ∀ Y : FunctionSpace Plane, Admissible Y → X.carrier ⊆ Y.carrier →
          Y.carrier ⊆ W.carrier) ∧
    (∀ X : FunctionSpace Plane, Admissible X → X.BoundedProduct → SmoothPowerControl X →
      (∀ f ∈ X.carrier, UniformContinuous (f : Plane → ℝ)) →
      ∃ Y : FunctionSpace Plane, Admissible Y ∧ X.carrier ⊂ Y.carrier) := by
  sorry

end OMA.S_mo_495139
