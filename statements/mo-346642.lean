import Mathlib

/-!
# Genericity in Colding-Minicozzi's "Generic mean curvature flow I; generic singularities"

Source: https://mathoverflow.net/questions/346642
- Question body: Asks for the exact meaning of "generic" in Colding-Minicozzi's paper
  *Generic mean curvature flow I; generic singularities* (Annals of Mathematics, 2012).
- Answer: Genericity in differential geometry is in the Baire category sense (a residual set,
  containing a countable intersection of open dense subsets, e.g. in the `C^∞` topology on
  hypersurfaces), which in Colding-Minicozzi I is combined with entropy-lowering normal
  perturbations of `F`-unstable self-shrinkers so that only `F`-stable self-shrinkers
  (spheres `S^n(√(2n))` and round cylinders `S^k(√(2k)) × ℝ^{n-k}`) persist generically.

Conventions & Scope:
- Part 1 (Baire-category / residual genericity and entropy-perturbation avoidance):
  Define `IsGenericSet S` as containing a countable intersection of open dense sets.
  Prove:
  1. Every generic set in a `BaireSpace` is dense (and nonempty on any nonempty space).
  2. Generic sets are closed under supersets and countable intersections.
  3. Perturbative avoidance criterion: for a continuous functional `f : X → ℝ` (modeling
     Colding-Minicozzi entropy `λ`), if every point at an unstable threshold `c` admits
     arbitrarily close perturbations strictly lowering `f` (or avoiding `c`), then `{x | f x < c}`
     (resp. `{x | f x ≠ c}`) is open dense and hence generic; consequently, avoiding any
     countable family of unstable levels `{c_k}` is generic and (in a `BaireSpace`) dense.
- Part 2 (Colding-Minicozzi Gaussian `F`-functional and entropy of spheres/cylinders):
  For dimension `n ≥ 1`, radius `R > 0`, and scale `t₀ > 0`, define the Gaussian `F`-functional
  `sphereF n R t₀ = (2√π / Γ((n+1)/2)) * (R² / (4 t₀))^(n/2) * exp(-R² / (4 t₀))`
  (which also equals `F_{0,t₀}(S^n(R) × ℝ^m)` for generalized cylinders since the Gaussian
  integral over the flat factors is `1`) and the scale-invariant entropy
  `sphereEntropy n = (2√π / Γ((n+1)/2)) * (n / (2e))^(n/2)`.
  Prove:
  1. For every `n ≥ 1` and `R > 0`, `t₀ ↦ sphereF n R t₀` attains its strict global maximum
     on `(0, ∞)` uniquely at `t₀ = R² / (2n)` (so at `t₀ = 1`, the unique self-shrinker radius
     is `R = √(2n)`), with maximum value `sphereEntropy n` independent of `R`.
  2. Exact low-dimensional entropies and Stone / Colding-Minicozzi strict monotonicity:
     `sphereEntropy 1 = √(2π / e)`, `sphereEntropy 2 = 4 / e`,
     `sphereEntropy 3 = √(27π / (2 e³))`, and
     `1 < sphereEntropy 3 < sphereEntropy 2 < sphereEntropy 1`.
- Part 3 (Exact Jacobi / `L`-operator spectrum and `F`-stability of round self-shrinker spheres):
  On `S^n(√(2n))`, the stability operator `L = Δ + |A|² + 1/2` has spherical-harmonic
  eigenvalues `shrinkerEigenvalue n k = k(k + n - 1)/(2n) - 1`.
  Prove that `shrinkerEigenvalue n 0 = -1 < 0` (dilation mode),
  `shrinkerEigenvalue n 1 = -1/2 < 0` (translation modes), and for every higher deformation
  mode `k ≥ 2`, `shrinkerEigenvalue n k ≥ 1/n > 0` (strict `F`-stability modulo dilations and
  translations).
- Not formalized: infinite-dimensional Fréchet `C^∞` manifold topology on embedded hypersurfaces
  in `ℝ^{n+1}` and the PDE proof of Colding-Minicozzi's classification of all `F`-stable
  self-shrinkers.
-/

namespace OMA.S_mo_346642

/-- A subset `S` of a topological space `X` is generic (in the Baire category / residual sense)
if it contains a countable intersection of open dense subsets. -/
def IsGenericSet {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ U : ℕ → Set X, (∀ n, IsOpen (U n) ∧ Dense (U n)) ∧ (⋂ n, U n) ⊆ S

/-- Gaussian `F`-functional `F_{0, t₀}(S^n(R))` (equivalently `F_{0, t₀}(S^n(R) × ℝ^m)`)
for a round `n`-sphere of radius `R > 0` at scale `t₀ > 0`. -/
noncomputable def sphereF (n : ℕ) (R t₀ : ℝ) : ℝ :=
  (2 * Real.sqrt Real.pi / Real.Gamma (((n : ℝ) + 1) / 2)) *
    (R ^ 2 / (4 * t₀)) ^ ((n : ℝ) / 2) * Real.exp (-(R ^ 2 / (4 * t₀)))

/-- Colding-Minicozzi entropy `λ(S^n) = sup_{t₀ > 0} F_{0, t₀}(S^n(R))` of an `n`-sphere
(and of any generalized cylinder `S^n × ℝ^m`). -/
noncomputable def sphereEntropy (n : ℕ) : ℝ :=
  (2 * Real.sqrt Real.pi / Real.Gamma (((n : ℝ) + 1) / 2)) *
    ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2)

/-- Eigenvalue of the Colding-Minicozzi stability operator `L = Δ + |A|² + 1/2` on the
degree-`k` spherical harmonics of the round self-shrinker sphere `S^n(√(2n))`. -/
noncomputable def shrinkerEigenvalue (n k : ℕ) : ℝ :=
  ((k : ℝ) * ((k : ℝ) + (n : ℝ) - 1)) / (2 * (n : ℝ)) - 1

/-- Main theorem combining Baire-category genericity and entropy-perturbation avoidance,
the Colding-Minicozzi `F`-functional and strict entropy ordering for spheres/cylinders,
and the exact stability spectrum of `S^n(√(2n))`. -/
theorem main :
    (∀ (X : Type) [TopologicalSpace X] [BaireSpace X],
      (∀ S : Set X, IsGenericSet S → Dense S) ∧
      (∀ S T : Set X, IsGenericSet S → S ⊆ T → IsGenericSet T) ∧
      (∀ A : ℕ → Set X, (∀ n, IsGenericSet (A n)) → IsGenericSet (⋂ n, A n)) ∧
      (∀ (f : X → ℝ) (c : ℝ), Continuous f →
        (∀ x, c ≤ f x → ∀ U ∈ nhds x, ∃ y ∈ U, f y < c) →
        IsOpen {x | f x < c} ∧ Dense {x | f x < c} ∧ IsGenericSet {x | f x < c}) ∧
      (∀ (f : X → ℝ) (c : ℕ → ℝ), Continuous f →
        (∀ n x, f x = c n → ∀ U ∈ nhds x, ∃ y ∈ U, f y ≠ c n) →
        IsGenericSet {x | ∀ n, f x ≠ c n} ∧ Dense {x | ∀ n, f x ≠ c n})) ∧
    ((∀ (n : ℕ) (hn : 1 ≤ n) (R : ℝ) (hR : 0 < R),
        sphereF n R (R ^ 2 / (2 * (n : ℝ))) = sphereEntropy n ∧
        (∀ t₀ : ℝ, 0 < t₀ → sphereF n R t₀ ≤ sphereEntropy n) ∧
        (∀ t₀ : ℝ, 0 < t₀ → (sphereF n R t₀ = sphereEntropy n ↔ t₀ = R ^ 2 / (2 * (n : ℝ)))) ∧
        (∀ t₀ : ℝ, 0 < t₀ → t₀ ≠ R ^ 2 / (2 * (n : ℝ)) → sphereF n R t₀ < sphereEntropy n)) ∧
      (sphereEntropy 1 = Real.sqrt (2 * Real.pi / Real.exp 1) ∧
       sphereEntropy 2 = 4 / Real.exp 1 ∧
       sphereEntropy 3 = Real.sqrt (27 * Real.pi / (2 * Real.exp 1 ^ 3)) ∧
       1 < sphereEntropy 3 ∧ sphereEntropy 3 < sphereEntropy 2 ∧ sphereEntropy 2 < sphereEntropy 1)) ∧
    (∀ (n : ℕ), 1 ≤ n →
      shrinkerEigenvalue n 0 = -1 ∧
      shrinkerEigenvalue n 1 = -(1 / 2 : ℝ) ∧
      shrinkerEigenvalue n 2 = 1 / (n : ℝ) ∧
      (∀ k : ℕ, 2 ≤ k → 1 / (n : ℝ) ≤ shrinkerEigenvalue n k) ∧
      (∀ k : ℕ, shrinkerEigenvalue n k < 0 ↔ k = 0 ∨ k = 1)) := by
  sorry

end OMA.S_mo_346642
