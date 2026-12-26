import Mathlib

/-!
# Euler forms from connections on a pulled back tangent bundle

Source: https://mathoverflow.net/questions/41596
Credit: @Kay0k1

Let `p : V → M` be a vector bundle or a sphere bundle with a metric connection on `p^*TM`.  The post asks
for a differential form on `V`, constructed from this connection, whose pullback by a section `s` of
`V` is an Euler form of `M`, as in the Mathai-Quillen and in the Finsler Gauss-Bonnet-Chern formulas.

The answer proved here in local coordinates: the Pfaffian of the curvature of the connection on `p^*TM`
is such a form, for every `V` and every section `s`.  Its pullback is the Pfaffian of the curvature
of the connection `s^*∇` on `s^*p^*TM = TM`, and `s^*∇` is again a metric connection.

* `W` and `E` are coordinate domains of `V` and of `M`.  A connection on an oriented bundle of rank
  `2m` is given in an oriented orthonormal frame, indexed by `Fin m × Fin 2`, by a matrix `A` of
  `1`-forms; it is a metric connection iff `A` is skew.
* `curv A` is `dA + A ∧ A`, and `euler A` is the `2m`-form `(2π)^(-m) Pf (curv A)`.
* `pull s A` is the pullback of a connection, and `gauge g A` is the matrix of the same connection
  in the frame changed by the function `g` with values in the orthogonal matrices.

(1) `s^*(euler A) = euler (s^* A)`, the main statement.
(2) `s^* A` is a metric connection if `A` is one.
(3) `euler (gauge g A) = det g · euler A`.  So for frames with the same orientation `euler A` does not
    depend on the frame, and the local forms give a form on all of `V`.
(4) If `p ∘ s = id`, then `s^*(p^* B) = B` for each connection `B` on `TM`.  So the Euler form of each
    metric connection of `TM` is obtained in this way, on each bundle `V` with a section.

Caveats: the statements are in charts.  The theorem of Chern-Gauss-Bonnet, that the integral of
`euler B` over a closed `M` is the Euler characteristic for each metric connection `B` on `TM`, is
cited and not formalized.  Sections with singularities are not treated.
-/

namespace OMA.S_mo_41596

open Matrix

/-- The index set of an orthonormal frame of a bundle of rank `2m`. -/
abbrev Ix (m : ℕ) : Type := Fin m × Fin 2

/-- The matrix of `1`-forms of a connection in a frame, on a coordinate domain `W`. -/
abbrev Conn (m : ℕ) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] : Type _ :=
  Ix m → Ix m → W → W →L[ℝ] ℝ

variable {m : ℕ} {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The value of the curvature `dA + A ∧ A` at the point `x` on the tangent vectors `u`, `v`. -/
noncomputable def curv (A : Conn m W) (x u v : W) : Matrix (Ix m) (Ix m) ℝ :=
  Matrix.of fun i j => fderiv ℝ (A i j) x u v - fderiv ℝ (A i j) x v u +
    ∑ k, (A i k x u * A k j x v - A i k x v * A k j x u)

/-- The value of the form `(2π)^(-m) Pf (curv A)` at the point `x` on the vectors `v`. -/
noncomputable def euler (A : Conn m W) (x : W) (v : Ix m → W) : ℝ :=
  (1 / ((2 * Real.pi) ^ m * (2 ^ m * m.factorial) * 2 ^ m)) *
    ∑ τ : Equiv.Perm (Ix m), ∑ σ : Equiv.Perm (Ix m),
      ((Equiv.Perm.sign τ : ℤ) : ℝ) * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin m, curv A x (v (τ (i, 0))) (v (τ (i, 1))) (σ (i, 0)) (σ (i, 1)))

/-- The pullback of a connection. -/
noncomputable def pull (s : E → W) (A : Conn m W) : Conn m E :=
  fun i j y => (A i j (s y)).comp (fderiv ℝ s y)

/-- The connection `g A g⁻¹ - (dg) g⁻¹`, for `g` with values in the orthogonal matrices. -/
noncomputable def gauge (g : W → Matrix (Ix m) (Ix m) ℝ) (A : Conn m W) : Conn m W :=
  fun i j x => (∑ k, ∑ l, (g x i k * g x j l) • A k l x) -
    ∑ k, g x j k • fderiv ℝ (fun z => g z i k) x

/-- The connection is compatible with the metric. -/
def IsMetric (A : Conn m W) : Prop := ∀ i j x, A i j x = - A j i x

theorem main :
    ∀ (m : ℕ) (W E : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Conn m W),
      -- (1) the pullback of the Euler form is the Euler form of the pulled back connection
      (∀ (s : E → W) (y : E), ContDiffAt ℝ 2 s y → (∀ i j, DifferentiableAt ℝ (A i j) (s y)) →
        ∀ v : Ix m → E, euler A (s y) (fun i => fderiv ℝ s y (v i)) = euler (pull s A) y v) ∧
      -- (2) the pulled back connection is a metric connection
      (IsMetric A → ∀ s : E → W, IsMetric (pull s A)) ∧
      -- (3) change of the orthonormal frame
      (∀ (g : W → Matrix (Ix m) (Ix m) ℝ) (x : W), (∀ z, g z * (g z)ᵀ = 1) →
        (∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) x) → (∀ i j, DifferentiableAt ℝ (A i j) x) →
        ∀ v : Ix m → W, euler (gauge g A) x v = (g x).det * euler A x v) ∧
      -- (4) all Euler forms of the base are obtained
      (∀ (B : Conn m E) (p : W → E) (s : E → W), Differentiable ℝ p → Differentiable ℝ s →
        (∀ y, p (s y) = y) → pull s (pull p B) = B) := by
  sorry

end OMA.S_mo_41596
