import Mathlib

/-!
# Eisenbud–Goto regularity bound for smooth complex projective varieties

Source: https://arxiv.org/abs/2601.16103 (J. I. Han, Conjecture 1.1 and the introduction), in the smooth
complex case posed at https://lefttosolve.com/p/eisenbud-goto-smooth-projective-varieties.
Original conjecture: D. Eisenbud, S. Goto, Linear free resolutions and minimal multiplicity,
J. Algebra 88 (1984).
Credit: @Pampasgras

Let `X ⊂ ℙ^N` over `ℂ`, `N ≥ 1`, be a smooth irreducible proper closed subvariety that lies in no
hyperplane, `n = dim X`, `c = N - n`, `d = deg X`. The conjecture says that for every integer `i ≥ 1`

  `H^i(ℙ^N, 𝓘_X(d - c + 1 - i)) = 0`,

that is, the ideal sheaf `𝓘_X` is `(d - c + 1)`-regular in the sense of Castelnuovo and Mumford.
The source asks whether this is true; `main` states it, for all such `X`.

## Conventions

* The variety. An irreducible (reduced) closed subvariety `X` of `ℙ^N` is given by its homogeneous
  ideal `I = I(X)` in `S = ℂ[x_0, …, x_N]`. These ideals are exactly the homogeneous prime ideals
  that do not contain all of `x_0, …, x_N` (Hartshorne, Algebraic Geometry, Exercises I.2.3 and
  I.2.4, and Corollary II.5.16). Proper means `X ≠ ℙ^N`, that is, `I ≠ 0`; for `X = ℙ^N` the ideal
  sheaf is zero and there would be nothing to prove. `X` lies in no hyperplane when `I` has no
  nonzero linear form.
* Dimension. `S / I` has Krull dimension `dim X + 1` (Hartshorne, Exercise I.2.6).
* Smoothness is the projective Jacobian criterion (Hartshorne, Theorem I.5.1 and Exercise I.5.8):
  at every point `[x]` of `X` the gradients of the equations of `X` span a space of dimension
  `N - n`. The gradients of all `f ∈ I` are used. At a point of `X` they span the same space as the
  gradients of a set of generators, because `∇(g f)(x) = g(x) ∇f(x)` when `f(x) = 0`. Over `ℂ` it
  is enough to look at the closed points.
* Degree. `d` is `n!` times the leading coefficient of the Hilbert polynomial of `S / I`, which has
  degree `n` (Hartshorne, Section I.7, Theorem I.7.5 and the definition after it). This is the
  number of points, with multiplicity, in which `X` meets a general linear subspace of codimension
  `n`, by Hartshorne, Theorem I.7.7, applied `n` times to general hyperplanes.
* Cohomology. `ℙ^N` is separated, `𝓘_X(k)` is quasi-coherent and the open sets
  `D₊(x_j) = {x_j ≠ 0}` are affine and cover `ℙ^N`, so `H^i(ℙ^N, 𝓘_X(k))` is the cohomology of the
  Cech complex of `𝓘_X(k)` for this cover (Hartshorne, Theorem III.4.5). Over
  `D₊(x_{j_0} ⋯ x_{j_p})` the sections of `𝓘_X(k)`, the sheaf of the graded module `I(k)`, are the
  elements of degree `k` in the localization of `I` at `x_{j_0} ⋯ x_{j_p}` (Hartshorne,
  Propositions II.5.11 and II.5.12). `I` has no torsion, so all of these lie in the fraction field
  of `S`, and restriction maps are inclusions there. Cochains are indexed by increasing sequences
  `j_0 < ⋯ < j_p`, as in Hartshorne, Section III.4.
* All twists are integers, so there is no truncated subtraction.

Checks made outside this file: the twisted cubic satisfies all hypotheses with `N = 3`, `n = 1`,
`d = 3`; `H^1(ℙ^1, 𝓞(-2))` computed with the definition below is not zero. The same Cech formula
over a finite field gave the known dimensions for `𝓞(k)` on `ℙ^1` and `ℙ^2`, a conic, the twisted
cubic, the smooth rational quartic in `ℙ^3` and the projected Veronese surface in `ℙ^4`. For the last
two `d - c + 1 = 3`, and `H^1(𝓘_X(1))` has dimension one, so the bound cannot be lowered there.
-/

namespace OMA.S_eisenbud_goto_smooth_projective_varieties

open MvPolynomial

/-- The homogeneous coordinate ring `S = ℂ[x_0, …, x_N]` of projective `N`-space. -/
abbrev Coord (N : ℕ) : Type := MvPolynomial (Fin (N + 1)) ℂ

/-- The standard grading of `S` by total degree. -/
abbrev Grading (N : ℕ) : ℕ → Submodule ℂ (Coord N) :=
  homogeneousSubmodule (Fin (N + 1)) ℂ

noncomputable local instance coordGrading (N : ℕ) : GradedAlgebra (Grading N) :=
  MvPolynomial.gradedAlgebra

/-! ### The variety, given by its homogeneous prime ideal -/

/-- `I` is the full homogeneous ideal `I(X)` of an irreducible closed subvariety `X` of `ℙ^N`:
a homogeneous prime ideal that does not contain all the coordinates, so that `X` is not empty. -/
def IsVarietyIdeal {N : ℕ} (I : Ideal (Coord N)) : Prop :=
  I.IsPrime ∧ I.IsHomogeneous (Grading N) ∧ ∃ j : Fin (N + 1), X j ∉ I

/-- `X` lies in no hyperplane: no nonzero linear form vanishes on `X`. -/
def IsNondegenerate {N : ℕ} (I : Ideal (Coord N)) : Prop :=
  ∀ l : Coord N, l.IsHomogeneous 1 → l ∈ I → l = 0

/-- `dim X = n`: the homogeneous coordinate ring `S / I(X)` has Krull dimension `n + 1`. -/
def HasDimension {N : ℕ} (I : Ideal (Coord N)) (n : ℕ) : Prop :=
  ringKrullDim (Coord N ⧸ I) = (n : WithBot ℕ∞) + 1

/-- The gradient `(∂f/∂x_0 (x), …, ∂f/∂x_N (x))` of `f` at a point `x` of the affine cone. -/
noncomputable def gradient {N : ℕ} (x : Fin (N + 1) → ℂ) (f : Coord N) : Fin (N + 1) → ℂ :=
  fun j => eval x (pderiv j f)

/-- `X`, of dimension `n`, is smooth: at every point `[x]` of `X` the Jacobian matrix of the
equations of `X` has rank `N - n` (written as rank `+ n = N`). -/
def IsSmoothOfDimension {N : ℕ} (I : Ideal (Coord N)) (n : ℕ) : Prop :=
  ∀ x : Fin (N + 1) → ℂ, x ≠ 0 → (∀ f ∈ I, eval x f = 0) →
    Module.finrank ℂ (Submodule.span ℂ (gradient x '' (I : Set (Coord N)))) + n = N

/-- The Hilbert function `t ↦ dim_ℂ (S / I(X))_t`. -/
noncomputable def hilbertFunction {N : ℕ} (I : Ideal (Coord N)) (t : ℕ) : ℕ :=
  Module.finrank ℂ ((Grading N t).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap)

/-- `X`, of dimension `n`, has degree `d`: the Hilbert polynomial of `X` has degree `n` and
leading coefficient `d / n!`. -/
def HasDegree {N : ℕ} (I : Ideal (Coord N)) (n d : ℕ) : Prop :=
  ∃ P : Polynomial ℚ, (∀ᶠ t : ℕ in Filter.atTop, P.eval (t : ℚ) = hilbertFunction I t) ∧
    P.natDegree = n ∧ (n.factorial : ℚ) * P.leadingCoeff = d

/-! ### Cohomology of the twisted ideal sheaf by the Cech complex -/

/-- The fraction field of `S`. Every module of sections below is a subset of it. -/
abbrev Frac (N : ℕ) : Type := FractionRing (Coord N)

/-- The product `x_σ = x_{σ 0} ⋯ x_{σ (p-1)}` of the coordinates in a `p`-element subset of
`{0, …, N}`, written as an increasing sequence `σ`. -/
noncomputable def coordProd {N p : ℕ} (σ : Fin p ↪o Fin (N + 1)) : Coord N :=
  ∏ j, X (σ j)

/-- The sections of `𝓘_X(k)` over the affine open set `D₊(x_σ)`: the degree `k` part of the
localization `I(X)[1 / x_σ]`, that is, all fractions `g / x_σ ^ m` with `g ∈ I(X)` homogeneous of
degree `k + m p`. -/
def twistedSections {N p : ℕ} (I : Ideal (Coord N)) (k : ℤ) (σ : Fin p ↪o Fin (N + 1)) :
    Set (Frac N) :=
  {s | ∃ (m e : ℕ) (g : Coord N), g ∈ I ∧ g.IsHomogeneous e ∧ (e : ℤ) = k + m * p ∧
    s * algebraMap (Coord N) (Frac N) (coordProd σ) ^ m = algebraMap (Coord N) (Frac N) g}

/-- The Cech differential `(δ b)_σ = ∑_j (-1)^j b_{σ without its j-th member}`. -/
noncomputable def cechDifferential {N p : ℕ} (b : (Fin p ↪o Fin (N + 1)) → Frac N) :
    (Fin (p + 1) ↪o Fin (N + 1)) → Frac N :=
  fun σ => ∑ j : Fin (p + 1), (-1) ^ (j : ℕ) * b ((Fin.succAboveOrderEmb j).trans σ)

/-- `H^i(ℙ^N, 𝓘_X(k)) = 0`, for `i ≥ 1`: every Cech `i`-cocycle of `𝓘_X(k)` for the standard
affine cover is a coboundary. An `i`-cochain has one entry for each `(i + 1)`-element subset of
`{0, …, N}`. -/
def CohomologyVanishes {N : ℕ} (I : Ideal (Coord N)) (k : ℤ) (i : ℕ) : Prop :=
  ∀ c : (Fin (i + 1) ↪o Fin (N + 1)) → Frac N,
    (∀ σ, c σ ∈ twistedSections I k σ) → cechDifferential c = 0 →
      ∃ b : (Fin i ↪o Fin (N + 1)) → Frac N,
        (∀ σ, b σ ∈ twistedSections I k σ) ∧ cechDifferential b = c

/-- **Eisenbud–Goto conjecture, smooth complex case.** For every `N ≥ 1` and every smooth irreducible
closed subvariety `X ≠ ℙ^N` of `ℙ^N` over `ℂ` that lies in no hyperplane, with homogeneous ideal `I`,
dimension `n`, codimension `N - n` and degree `d`, and for every `i ≥ 1`,
`H^i(ℙ^N, 𝓘_X(d - (N - n) + 1 - i)) = 0`. -/
theorem main :
    ∀ (N : ℕ) (I : Ideal (Coord N)) (n d : ℕ), 1 ≤ N →
      IsVarietyIdeal I → I ≠ ⊥ → IsNondegenerate I →
      HasDimension I n → IsSmoothOfDimension I n → HasDegree I n d →
      ∀ i : ℕ, 1 ≤ i →
        CohomologyVanishes I ((d : ℤ) - ((N : ℤ) - (n : ℤ)) + 1 - (i : ℤ)) i := by
  sorry

end OMA.S_eisenbud_goto_smooth_projective_varieties
