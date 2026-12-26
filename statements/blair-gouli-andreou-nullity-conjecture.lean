import Mathlib

/-!
# Complete Sasakian manifolds of proper 1-nullity rank 3 (after Blair and Gouli-Andreou)

Source: https://arxiv.org/abs/2612.27147
(B. Cappelletti-Montano, A. De Nicola, Remark 4.1; the background is a conjecture of D. E. Blair and
F. Gouli-Andreou on the 1-nullity of Sasakian manifolds.)
Catalogue: https://lefttosolve.com/p/blair-gouli-andreou-nullity-conjecture
Credit: @Pampasgras

Question: let `(M, φ, ξ, η, g)` be a connected complete Sasakian manifold of proper 1-nullity rank
`3`. Must it admit, near every point, a 3-Sasakian structure compatible with its Sasakian structure?
`main` states the answer yes.

SCOPE. The text of the catalogue differs from the paper, and `main` follows the paper. In the paper,
rank `3` means that the 1-nullity index equals `3` at every point of `M`, and proper means
`3 < dim M`. The catalogue assumes only that the minimum of the index over `M` is `3`. That is a
weaker hypothesis, because the index of a Sasakian manifold can vary from point to point
(Proposition 3.8 of the paper), so the catalogue text is formally the stronger claim. A proof of
`main` answers the open question of the paper (Remark 4.1) with yes, but does not cover manifolds
whose index is `3` at some points and larger at others. A counterexample to `main` answers that
question with no and refutes the catalogue text as well.

Conventions, all from section 2 of the paper:
* `(M, g)` carries Mathlib's standard block for a `C^∞` Riemannian manifold
  (`Mathlib/Geometry/Manifold/Riemannian/Basic.lean`), modelled on `ℝ²ⁿ⁺¹`, so without boundary. Its
  distance is the Riemannian distance, and `CompleteSpace M` is completeness for it.
* Curvature and covariant derivatives are the classical coordinate expressions of the Levi-Civita
  connection, evaluated at a point `p` in the preferred chart `extChartAt` at `p`; they are
  tensorial, so the chart does not matter. `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`, so the
  unit sphere has `R(X, Y) Z = g(Y, Z) X - g(X, Z) Y`.
* A contact metric structure satisfies `φ² = -Id + η ⊗ ξ`, `η = g(ξ, ·)`,
  `g(φX, φY) = g(X, Y) - η(X) η(Y)` and `dη(X, Y) = 2 g(X, φY)`, with
  `dη(X, Y) = X(η(Y)) - Y(η(X)) - η([X, Y])`. Together with `η(ξ) = 1` this makes `η` a contact form
  with Reeb field `ξ`: on `ker η` the form `dη` is nondegenerate, as `dη(X, φX) = -2 |X|²`, and
  `dη(ξ, ·) = 0`, as `φξ = 0`. The structure is Sasakian if `(∇_X φ) Y = g(X, Y) ξ - η(Y) X`.
* The 1-nullity space at `p` consists of the `Z` with `R(X, Y) Z = g(Y, Z) X - g(X, Z) Y` for all
  `X, Y`. By the symmetries of the curvature tensor this is the space that the catalogue describes
  with the condition on the first argument of `R`.
* A 3-Sasakian structure consists of three Sasakian structures with the same metric whose complex
  structures `I₁, I₂, I₃` on the cone `ℝ_{>0} × M` satisfy the quaternionic relations
  `I₁² = I₂² = I₃² = I₁ I₂ I₃ = -Id`. For a Sasakian structure, `I E = -ξ` and `I X = φX + η(X) E`,
  where `E` is the Euler field, and `I² = -Id` is automatic. Compatible means that the first of the
  three is the given structure. (Any other numbering can be brought to this one.) By Theorem 1.2 of
  the paper, for proper rank `3` this is the same as asking only for some such triple with metric
  `g` near every point, which is the paper's definition of locally 3-Sasakian.
-/

namespace OMA.S_blair_gouli_andreou_nullity_conjecture

open Bundle
open scoped Manifold ContDiff

/-- The model space `ℝᵈ`. -/
abbrev Model (d : ℕ) := EuclideanSpace ℝ (Fin d)

section Coordinates

variable {d : ℕ}

/-- The partial derivative `∂ᵢ f (x)`. -/
noncomputable def partialDeriv (i : Fin d) (f : Model d → ℝ) (x : Model d) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The Christoffel symbol `Γᵏᵢⱼ = ½ ∑ₗ gᵏˡ (∂ᵢ gⱼₗ + ∂ⱼ gᵢₗ - ∂ₗ gᵢⱼ)`. -/
noncomputable def christoffel (g : Model d → Matrix (Fin d) (Fin d) ℝ) (k i j : Fin d)
    (x : Model d) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (g x)⁻¹ k l *
    (partialDeriv i (fun y => g y j l) x + partialDeriv j (fun y => g y i l) x -
      partialDeriv l (fun y => g y i j) x)

/-- `R(∂ᵢ, ∂ⱼ) ∂ₖ = ∑ₐ Rᵃᵢⱼₖ ∂ₐ` with `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`. -/
noncomputable def curvatureCoeff (g : Model d → Matrix (Fin d) (Fin d) ℝ) (a i j k : Fin d)
    (x : Model d) : ℝ :=
  partialDeriv i (christoffel g a j k) x - partialDeriv j (christoffel g a i k) x +
    ∑ b, (christoffel g a i b x * christoffel g b j k x -
      christoffel g a j b x * christoffel g b i k x)

end Coordinates

section Manifold

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M] [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 d) x)]

/-- The coefficient matrix `gᵢⱼ(x)` of the Riemannian metric in the chart at `p`. -/
noncomputable def metricInChart (p : M) (x : Model d) : Matrix (Fin d) (Fin d) ℝ :=
  let D := mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) p).symm x
  Matrix.of fun i j => inner ℝ (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

/-- The coordinates, in the chart at `p`, of a tangent vector `v` at a point `q` of that chart. -/
noncomputable def coords (p q : M) (v : TangentSpace (𝓡 d) q) : Model d :=
  mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) p) q v

/-- The tangent vector at `p` whose coordinates in the chart at `p` are `c`. -/
noncomputable def ofCoords (p : M) (c : Fin d → ℝ) : TangentSpace (𝓡 d) p :=
  mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) p).symm (extChartAt (𝓡 d) p p) (WithLp.toLp 2 c)

/-- The curvature tensor `R(u, v) w` at `p`. -/
noncomputable def curvature (p : M) (u v w : TangentSpace (𝓡 d) p) : TangentSpace (𝓡 d) p :=
  ofCoords p fun a => ∑ i, ∑ j, ∑ k,
    curvatureCoeff (metricInChart p) a i j k (extChartAt (𝓡 d) p p) *
      coords p p u i * coords p p v j * coords p p w k

/-- The derivative of a real function `h` at `p` in the direction of the tangent vector `u`. -/
noncomputable def dirDeriv (h : M → ℝ) (p : M) (u : TangentSpace (𝓡 d) p) : ℝ :=
  mfderiv (𝓡 d) 𝓘(ℝ, ℝ) h p u

/-- The covariant derivative `∇_u Y` at `p` of a vector field `Y`: in the chart at `p` its `k`-th
coordinate is `u(Yᵏ) + ∑ᵢⱼ Γᵏᵢⱼ uⁱ Yʲ`. -/
noncomputable def covDeriv (Y : (q : M) → TangentSpace (𝓡 d) q) (p : M)
    (u : TangentSpace (𝓡 d) p) : TangentSpace (𝓡 d) p :=
  ofCoords p fun k =>
    dirDeriv (fun q => coords p q (Y q) k) p u +
      ∑ i, ∑ j, christoffel (metricInChart p) k i j (extChartAt (𝓡 d) p p) *
        coords p p u i * coords p p (Y p) j

variable (d M) in
/-- The tensors `(φ, ξ, η)` of a contact metric structure on `(M, g)`. -/
structure ContactTensors where
  /-- the `(1,1)`-tensor `φ` -/
  phi : (p : M) → TangentSpace (𝓡 d) p →L[ℝ] TangentSpace (𝓡 d) p
  /-- the Reeb vector field `ξ` -/
  xi : (p : M) → TangentSpace (𝓡 d) p
  /-- the contact form `η` -/
  eta : (p : M) → TangentSpace (𝓡 d) p →L[ℝ] ℝ

/-- `dη(u, v)` at `p`, for `dη(X, Y) = X(η(Y)) - Y(η(X)) - η([X, Y])`:
in coordinates `∑ᵢⱼ (∂ᵢ ηⱼ - ∂ⱼ ηᵢ) uⁱ vʲ`. -/
noncomputable def extDerivForm (η : (p : M) → TangentSpace (𝓡 d) p →L[ℝ] ℝ) (p : M)
    (u v : TangentSpace (𝓡 d) p) : ℝ :=
  let x := extChartAt (𝓡 d) p p
  let c : Fin d → Model d → ℝ := fun j y =>
    η ((extChartAt (𝓡 d) p).symm y)
      (mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) p).symm y (EuclideanSpace.single j 1))
  ∑ i, ∑ j, (partialDeriv i (c j) x - partialDeriv j (c i) x) * coords p p u i * coords p p v j

/-- The vector field `Y` is smooth on `U`. -/
def IsSmoothFieldOn (Y : (p : M) → TangentSpace (𝓡 d) p) (U : Set M) : Prop :=
  ContMDiffOn (𝓡 d) (𝓡 d).tangent ∞ (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 d) M)) U

/-- On the open set `U`, `S` is a smooth contact metric structure for the metric of `M`, and it is
Sasakian: `(∇_X φ) Y = ∇_X (φY) - φ (∇_X Y) = g(X, Y) ξ - η(Y) X`. The form `η = g(ξ, ·)` is smooth
because `ξ` is. -/
def IsSasakianOn (S : ContactTensors d M) (U : Set M) : Prop :=
  IsSmoothFieldOn S.xi U ∧
  ContMDiffOn (𝓡 d) ((𝓡 d).prod 𝓘(ℝ, Model d →L[ℝ] Model d)) ∞
    (fun p => (TotalSpace.mk' (Model d →L[ℝ] Model d) p (S.phi p) :
      TotalSpace (Model d →L[ℝ] Model d)
        (fun p : M => TangentSpace (𝓡 d) p →L[ℝ] TangentSpace (𝓡 d) p))) U ∧
  ∀ p ∈ U,
    (∀ X, S.eta p X = inner ℝ (S.xi p) X) ∧
    S.eta p (S.xi p) = 1 ∧
    (∀ X, S.phi p (S.phi p X) = -X + S.eta p X • S.xi p) ∧
    (∀ X Y, inner ℝ (S.phi p X) (S.phi p Y) = inner ℝ X Y - S.eta p X * S.eta p Y) ∧
    (∀ X Y, extDerivForm S.eta p X Y = 2 * inner ℝ X (S.phi p Y)) ∧
    ∀ (X : TangentSpace (𝓡 d) p) (Y : (q : M) → TangentSpace (𝓡 d) q), IsSmoothFieldOn Y Set.univ →
      covDeriv (fun q => S.phi q (Y q)) p X - S.phi p (covDeriv Y p X) =
        (inner ℝ X (Y p) : ℝ) • S.xi p - S.eta p (Y p) • X

/-- The 1-nullity space at `p`: all `Z` with `R(X, Y) Z = g(Y, Z) X - g(X, Z) Y` for all `X, Y`. -/
def nullitySpace (p : M) : Set (TangentSpace (𝓡 d) p) :=
  {Z | ∀ X Y : TangentSpace (𝓡 d) p,
    curvature p X Y Z = (inner ℝ Y Z : ℝ) • X - (inner ℝ X Z : ℝ) • Y}

variable (d) in
/-- The 1-nullity index at `p`, the dimension of the 1-nullity space (which is a linear subspace). -/
noncomputable def nullityIndex (p : M) : ℕ :=
  Set.finrank ℝ (nullitySpace (d := d) p)

/-- The almost complex structure of the cone over `M` at the point `p` of the link `r = 1`, on
`ℝ E ⊕ T_p M`: `I E = -ξ` and `I X = φX + η(X) E`. A pair `(a, X)` stands for `a E + X`. -/
noncomputable def coneStructure (S : ContactTensors d M) (p : M)
    (w : ℝ × TangentSpace (𝓡 d) p) : ℝ × TangentSpace (𝓡 d) p :=
  (S.eta p w.2, S.phi p w.2 - w.1 • S.xi p)

/-- Near every point the Sasakian structure `S` extends to a 3-Sasakian structure: there are two more
Sasakian structures `S₂, S₃` for the same metric with `I₁ I₂ I₃ = -Id` on the cone. -/
def ExtendsLocallyToThreeSasakian (S : ContactTensors d M) : Prop :=
  ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ S₂ S₃ : ContactTensors d M,
    IsSasakianOn S₂ U ∧ IsSasakianOn S₃ U ∧
      ∀ q ∈ U, ∀ w, coneStructure S q (coneStructure S₂ q (coneStructure S₃ q w)) = -w

end Manifold

/-- A connected complete Sasakian manifold of dimension `2n + 1 > 3` whose 1-nullity index is `3` at
every point is locally 3-Sasakian, by an extension of the given Sasakian structure. -/
theorem main :
    ∀ (n : ℕ) (M : Type) [EMetricSpace M] [ChartedSpace (Model (2 * n + 1)) M]
      [IsManifold (𝓡 (2 * n + 1)) ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace (𝓡 (2 * n + 1)) x)]
      [IsContMDiffRiemannianBundle (𝓡 (2 * n + 1)) ∞ (Model (2 * n + 1))
        (fun x : M => TangentSpace (𝓡 (2 * n + 1)) x)]
      [IsRiemannianManifold (𝓡 (2 * n + 1)) M] [CompleteSpace M] [ConnectedSpace M]
      (S : ContactTensors (2 * n + 1) M), IsSasakianOn S Set.univ →
      (∀ p : M, nullityIndex (2 * n + 1) p = 3) →
      3 < 2 * n + 1 → ExtendsLocallyToThreeSasakian S := by
  sorry

end OMA.S_blair_gouli_andreou_nullity_conjecture
