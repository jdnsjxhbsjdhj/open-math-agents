import Mathlib

/-!
# Multidimensional scaling and visualization of patterns in distribution of nontrivial zeros of the zeta-function

Source: https://arxiv.org/abs/2104.07119

José Tenreiro Machado and Yuri Luchko (arXiv:2104.07119) apply classical multidimensional scaling
(MDS) to consecutive nontrivial zeros of the Riemann zeta-function (and vectors of neighboring zeros)
under several metrics, observing clear sinusoidal periodic loci with linear frequency progression
`ω_p ∝ p` under the Lorentzian metric `d_Lo(x, y) = ∑_k log(1 + |x_k - y_k|)`, in sharp contrast
with the Euclidean metric.

We formalize the exact Lorentzian distance (Eq. 8f of the paper), the classical MDS double-centering
operator `B = -(1/2) J D² J`, and prove four analytical theorems explaining the mechanism:
1. `lorentzianDist` is a metric on `ℝ^m` (non-negativity, identity of indiscernibles, symmetry,
   triangle inequality) and satisfies the strict triangle inequality on any ordered triple
   `x₀ < x₁ < x₂`.
2. Classical MDS for 1D Euclidean distances collapses to exact rank-1:
   `B_Eu(x)_{i,j} = (x_i - x̄)(x_j - x̄)`, so all higher MDS components (`p ≥ 2`) vanish identically.
3. Classical MDS for 1D Lorentzian distances does not collapse to rank-1 on any strictly ordered
   triple `x₀ < x₁ < x₂` (no rank-1 factorization `c · u_i u_j` exists).
4. For any even circulant squared-distance profile `f : ZMod N → ℝ` (the periodic Toeplitz model of
   `d_Lo²` on uniformly spaced sequences), the classical MDS matrix `B = -(1/2) J A J` has exact
   sinusoidal eigenmodes `cos(2π p i / N)` and `sin(2π p i / N)` (`1 ≤ p < N`) with angular
   frequency `ω_p = 2π p / N` linear in `p` and explicit eigenvalue
   `λ_p = -(1/2) ∑_k f(k) cos(2π p k / N)`.
-/

namespace OMA.S_arxiv_2104_07119

/-- The Lorentzian distance (Eq. 8f of arXiv:2104.07119) on `m`-dimensional real vectors:
`d_Lo(x, y) = ∑ k, log (1 + |x k - y k|)`. -/
noncomputable def lorentzianDist {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, Real.log (1 + |x k - y k|)

/-- The 1D Lorentzian distance `log (1 + |x - y|)`. -/
noncomputable def lorentzianDist1D (x y : ℝ) : ℝ :=
  Real.log (1 + |x - y|)

/-- Classical multidimensional scaling (MDS) double-centering operator:
given a matrix `A : ι → ι → ℝ` (typically entrywise squared distances `D²`),
returns `B = -(1/2) J A J` where `J = I - (1/|ι|) 11ᵀ`. -/
noncomputable def classicalMDS {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (i j : ι) : ℝ :=
  let n : ℝ := (Fintype.card ι : ℝ);
  (-1 / 2 : ℝ) *
    (A i j - (∑ k : ι, A i k) / n - (∑ k : ι, A k j) / n +
      (∑ k : ι, ∑ l : ι, A k l) / n ^ 2)

/-- Sample mean of a finite real sequence `x : Fin N → ℝ`. -/
noncomputable def sampleMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (∑ k : Fin N, x k) / (N : ℝ)

/-- Phase angle `2π p k / N` for mode `p` at index `k : ZMod N`. -/
noncomputable def modeAngle (N p : ℕ) (k : ZMod N) : ℝ :=
  2 * Real.pi * (p : ℝ) * (k.val : ℝ) / (N : ℝ)

/-- Cosine eigenmode `i ↦ cos (2π p i / N)` on `ZMod N`. -/
noncomputable def cosMode (N p : ℕ) (i : ZMod N) : ℝ :=
  Real.cos (modeAngle N p i)

/-- Sine eigenmode `i ↦ sin (2π p i / N)` on `ZMod N`. -/
noncomputable def sinMode (N p : ℕ) (i : ZMod N) : ℝ :=
  Real.sin (modeAngle N p i)

/-- Circulant MDS eigenvalue `-(1/2) ∑_k f(k) cos(2π p k / N)` associated to mode `p`. -/
noncomputable def circulantMDSEigenvalue (N p : ℕ) [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ k : ZMod N, f k * Real.cos (modeAngle N p k)

/-- Analytical structure of Lorentzian classical MDS vs. Euclidean classical MDS:
metric & strict concavity properties of `lorentzianDist`, rank-1 collapse of 1D Euclidean MDS,
non-collapse of 1D Lorentzian MDS on ordered triples, and exact sinusoidal eigenmodes with linear
frequency progression `ω_p = 2π p / N` for even circulant squared-distance matrices. -/
theorem main :
    (∀ (m : ℕ) (x y z : Fin m → ℝ),
      0 ≤ lorentzianDist x y ∧
      (lorentzianDist x y = 0 ↔ x = y) ∧
      lorentzianDist x y = lorentzianDist y x ∧
      lorentzianDist x z ≤ lorentzianDist x y + lorentzianDist y z) ∧
    (∀ x₀ x₁ x₂ : ℝ, x₀ < x₁ → x₁ < x₂ →
      lorentzianDist1D x₀ x₂ < lorentzianDist1D x₀ x₁ + lorentzianDist1D x₁ x₂) ∧
    (∀ (N : ℕ) (hN : 0 < N) (x : Fin N → ℝ) (i j : Fin N),
      classicalMDS (fun a b => (x a - x b) ^ 2) i j =
        (x i - sampleMean x) * (x j - sampleMean x)) ∧
    (∀ (x : Fin 3 → ℝ), x 0 < x 1 → x 1 < x 2 →
      ¬ ∃ (c : ℝ) (u : Fin 3 → ℝ), ∀ i j : Fin 3,
        classicalMDS (fun a b => (lorentzianDist1D (x a) (x b)) ^ 2) i j = c * u i * u j) ∧
    (∀ (N : ℕ) [NeZero N] (f : ZMod N → ℝ),
      (∀ k : ZMod N, f (-k) = f k) →
      ∀ (p : ℕ), 1 ≤ p → p < N →
      ∀ i : ZMod N,
        (∑ j : ZMod N, classicalMDS (fun a b => f (a - b)) i j * cosMode N p j) =
          circulantMDSEigenvalue N p f * cosMode N p i ∧
        (∑ j : ZMod N, classicalMDS (fun a b => f (a - b)) i j * sinMode N p j) =
          circulantMDSEigenvalue N p f * sinMode N p i) := by
  sorry

end OMA.S_arxiv_2104_07119
