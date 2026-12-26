import Mathlib

/-!
# Chen's biharmonic conjecture in codimension at least two

Source: https://arxiv.org/abs/1307.0245
(Bang-Yen Chen, Some open problems and conjectures on submanifolds of finite type, Soochow J.
Math. 17 (1991), 169-188; 2013 and 2022 surveys)
Credit: @TurtlesMaster1

Let `m ≥ 1` and `n ≥ m + 2` (codimension at least two). Chen's biharmonic conjecture asserts that
every smooth biharmonic isometric immersion `F : (M^m, g) → ℝ^n` from an `m`-dimensional smooth
Riemannian manifold without boundary into Euclidean space (`Δ_g² F = 0` identically on `M`) is
minimal (`Δ_g F = 0` identically on `M`), with no completeness or compactness assumption. Note that
restricting to `n ≥ m + 2` does not lose hypersurfaces (`n = m + 1`), since any hypersurface
`M^m → ℝ^{m+1}` embeds into `ℝ^{m+2}` with unchanged induced metric, biharmonicity, and minimality;
thus the statement is equivalent to the full conjecture for each `m ≥ 1`.

Because no completeness or compactness is assumed, the statement is purely local: every smooth
`m`-manifold without boundary is covered by coordinate charts `U ⊂ ℝ^m` (open subsets of `ℝ^m`),
and on each chart an isometric immersion `F : U → ℝ^n` uniquely determines the metric tensor
`g_{ij}(u) = ⟨∂_i F(u), ∂_j F(u)⟩` with `det g(u) ≠ 0` (full-rank differential). Conversely, any
smooth immersion `F : U → ℝ^n` on a nonempty open `U ⊂ ℝ^m` equipped with its pullback metric `g`
is an `m`-dimensional Riemannian manifold without boundary isometrically immersed in `ℝ^n`.

In chart coordinates, the Laplace-Beltrami operator `Δ_g = div_g ∇_g` acts on scalar functions
`φ : (Fin m → ℝ) → ℝ` by
`Δ_g φ(u) = (1 / √(det g(u))) ∑_i ∂_i (√(det g(u)) ∑_j (g(u)⁻¹)_{ij} ∂_j φ(u))`,
and acts componentwise on `F`. Both `Δ_g² F = 0` and `Δ_g F = 0` are invariant under the sign
convention for `Δ_g`.
-/

namespace OMA.S_chen_biharmonic_submanifold_conjecture

open BigOperators

/-- The induced Riemannian metric tensor `g_{ij}(u) = ⟨∂_i F(u), ∂_j F(u)⟩` of an immersion
`F : (Fin m → ℝ) → (Fin n → ℝ)`. -/
noncomputable def inducedMetric {m n : ℕ} (F : (Fin m → ℝ) → (Fin n → ℝ))
    (u : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j =>
    ∑ k : Fin n,
      fderiv ℝ F u (Pi.single i (1 : ℝ)) k * fderiv ℝ F u (Pi.single j (1 : ℝ)) k

/-- The Laplace-Beltrami operator `Δ_g φ = (1 / √(det g)) ∑_i ∂_i (√(det g) ∑_j g^{ij} ∂_j φ)`
for the induced metric `g` of `F`. -/
noncomputable def laplaceBeltrami {m n : ℕ} (F : (Fin m → ℝ) → (Fin n → ℝ))
    (φ : (Fin m → ℝ) → ℝ) (u : Fin m → ℝ) : ℝ :=
  (1 / Real.sqrt (inducedMetric F u).det) *
    ∑ i : Fin m,
      fderiv ℝ (fun v : Fin m → ℝ =>
        Real.sqrt (inducedMetric F v).det *
          ∑ j : Fin m, (inducedMetric F v)⁻¹ i j *
            fderiv ℝ φ v (Pi.single j (1 : ℝ))) u (Pi.single i (1 : ℝ))

/-- Componentwise Laplace-Beltrami operator `Δ_g` applied to a vector-valued map
`G : (Fin m → ℝ) → (Fin n → ℝ)`. -/
noncomputable def laplaceBeltramiVec {m n : ℕ} (F G : (Fin m → ℝ) → (Fin n → ℝ))
    (u : Fin m → ℝ) : Fin n → ℝ :=
  fun k => laplaceBeltrami F (fun v => G v k) u

/-- Chen's biharmonic conjecture in codimension at least two (`m ≥ 1`, `n ≥ m + 2`): every smooth
biharmonic immersion `F : U → ℝ^n` on an open `U ⊂ ℝ^m` (`Δ_g² F = 0` on `U`) is minimal
(`Δ_g F = 0` on `U`). -/
theorem main :
    ∀ (m n : ℕ), 1 ≤ m → m + 2 ≤ n →
      ∀ (U : Set (Fin m → ℝ)) (F : (Fin m → ℝ) → (Fin n → ℝ)),
        IsOpen U →
        ContDiffOn ℝ (⊤ : ℕ∞) F U →
        (∀ u ∈ U, (inducedMetric F u).det ≠ 0) →
        (∀ u ∈ U, laplaceBeltramiVec F (laplaceBeltramiVec F F) u = 0) →
        ∀ u ∈ U, laplaceBeltramiVec F F u = 0 := by
  sorry

end OMA.S_chen_biharmonic_submanifold_conjecture
