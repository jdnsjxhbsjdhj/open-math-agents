import Mathlib

/-!
# Local 3D Weinstein Conjecture for isolated invariant sets of Reeb flows

Source: https://arxiv.org/abs/2611.39584
(Umberto Leone Hryniewicz and Patrice Le Calvez, Local 3D Weinstein Conjecture, SIGMA 22 (2026)
120, Conjecture 1.1)
Credit: @TurtlesMaster1

Conjecture 1.1 of Hryniewicz and Le Calvez asserts that every compact, nonempty, isolated
invariant set `K` of a smooth Reeb flow `φ_α^t` on a smooth 3-manifold `M` without boundary
contains a periodic orbit (`∃ p ∈ K, ∃ T > 0, φ_α^T(p) = p`). The classical 3D Weinstein
conjecture is the special case where `M` is closed and `K = M`. (Note: the Left to Solve summary
mentions closed contact 3-manifolds, while the authoritative Conjecture 1.1 of arXiv:2611.39584
states the conjecture for any smooth 3-manifold with a smooth Reeb flow; here we match the
authoritative source, which includes closed 3-manifolds as a special case.)

By the Whitney embedding theorem, every smooth (second-countable, Hausdorff) 3-manifold `M`
without boundary admits a smooth proper embedding into `ℝ⁷`, realizing `M` as a closed smooth
embedded 3-submanifold of `ℝ⁷` (admitting smooth slice charts everywhere). Because `M` is closed
in `ℝ⁷`, every smooth 1-form on `M` extends to a smooth 1-form `α_x(v) = ⟨A(x), v⟩` on `ℝ⁷`
defined by a smooth map `A : ℝ⁷ → ℝ⁷`. Its exterior derivative on tangent vectors `u, v ∈ T_x M`
is `dα_x(u, v) = ⟨DA(x)(u), v⟩ - ⟨DA(x)(v), u⟩`, the contact condition `α ∧ dα ≠ 0` on `T_x M`
is the nonvanishing of `α(e₀) dα(e₁, e₂) + α(e₁) dα(e₂, e₀) + α(e₂) dα(e₀, e₁)` for some
`e₀, e₁, e₂ ∈ T_x M`, and the Reeb vector field `R_α(x) ∈ T_x M` is uniquely determined by
`α_x(R_α(x)) = 1` and `dα_x(R_α(x), v) = 0` for all `v ∈ T_x M`.
-/

namespace OMA.S_local_3d_weinstein_conjecture_isolated_invariant_sets

open BigOperators

/-- Ambient Euclidean space `ℝ⁷` for Whitney embeddings of smooth 3-manifolds. -/
abbrev E7 := Fin 7 → ℝ

/-- Standard Euclidean inner product on `ℝ⁷`. -/
def eInner (u v : E7) : ℝ :=
  ∑ i : Fin 7, u i * v i

/-- `M ⊆ ℝ⁷` is a closed smooth embedded 3-dimensional submanifold without boundary, given by
smooth slice charts around every point `x ∈ M`. -/
def IsSmooth3Submanifold (M : Set E7) : Prop :=
  IsClosed M ∧
  ∀ x ∈ M,
    ∃ (W V : Set E7) (ψ ψInv : E7 → E7),
      IsOpen W ∧ IsOpen V ∧ x ∈ W ∧ (0 : E7) ∈ V ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ψ W ∧ ContDiffOn ℝ (⊤ : ℕ∞) ψInv V ∧
      (∀ y ∈ W, ψ y ∈ V ∧ ψInv (ψ y) = y) ∧
      (∀ z ∈ V, ψInv z ∈ W ∧ ψ (ψInv z) = z) ∧
      (∀ y ∈ W, y ∈ M ↔ (ψ y 3 = 0 ∧ ψ y 4 = 0 ∧ ψ y 5 = 0 ∧ ψ y 6 = 0))

/-- `v ∈ ℝ⁷` is tangent to the smooth embedded submanifold `M` at `x ∈ M`. -/
def IsTangent (M : Set E7) (x v : E7) : Prop :=
  ∃ (ε : ℝ) (γ : ℝ → E7),
    0 < ε ∧
    ContDiffOn ℝ (⊤ : ℕ∞) γ (Set.Ioo (-ε) ε) ∧
    (∀ t ∈ Set.Ioo (-ε) ε, γ t ∈ M) ∧
    γ 0 = x ∧
    HasDerivAt γ v 0

/-- Smooth 1-form `α_x(v) = ⟨A(x), v⟩` on `ℝ⁷` defined by `A : ℝ⁷ → ℝ⁷`. -/
def oneForm (A : E7 → E7) (x v : E7) : ℝ :=
  eInner (A x) v

/-- Exterior derivative `dα_x(u, v) = ⟨DA(x)(u), v⟩ - ⟨DA(x)(v), u⟩` of `α`. -/
noncomputable def extDeriv (A : E7 → E7) (x u v : E7) : ℝ :=
  eInner (fderiv ℝ A x u) v - eInner (fderiv ℝ A x v) u

/-- `α` restricts to a contact form on the 3-manifold `M` (`α ∧ dα ≠ 0` everywhere on `M`). -/
def IsContactForm (M : Set E7) (A : E7 → E7) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) A ∧
  ∀ x ∈ M,
    ∃ e0 e1 e2 : E7,
      IsTangent M x e0 ∧ IsTangent M x e1 ∧ IsTangent M x e2 ∧
      oneForm A x e0 * extDeriv A x e1 e2 +
        oneForm A x e1 * extDeriv A x e2 e0 +
        oneForm A x e2 * extDeriv A x e0 e1 ≠ 0

/-- `R : ℝ⁷ → ℝ⁷` is the Reeb vector field of the contact form `A` on `M`. -/
def IsReebVectorField (M : Set E7) (A R : E7 → E7) : Prop :=
  ∀ x ∈ M,
    IsTangent M x (R x) ∧
    oneForm A x (R x) = 1 ∧
    (∀ v : E7, IsTangent M x v → extDeriv A x (R x) v = 0)

/-- `φ : ℝ → ℝ⁷ → ℝ⁷` is the global smooth Reeb flow of `R` on `M`. -/
def IsReebFlow (M : Set E7) (R : E7 → E7) (φ : ℝ → E7 → E7) : Prop :=
  (∀ x ∈ M, φ 0 x = x) ∧
  (∀ (t : ℝ), ∀ x ∈ M, φ t x ∈ M) ∧
  (∀ (s t : ℝ), ∀ x ∈ M, φ s (φ t x) = φ (s + t) x) ∧
  (∀ (t : ℝ), ∀ x ∈ M, HasDerivAt (fun s : ℝ => φ s x) (R (φ t x)) t)

/-- `K ⊆ M` is a compact, nonempty, isolated invariant set for the flow `φ` on `M`: `K` is
`φ`-invariant and equals the maximal invariant subset `⋂_{t ∈ ℝ} φ^t(U ∩ M)` of some open
neighborhood `U ∩ M` of `K` in `M`. -/
def IsIsolatedInvariantSet (M : Set E7) (φ : ℝ → E7 → E7) (K : Set E7) : Prop :=
  K ⊆ M ∧
  IsCompact K ∧
  K.Nonempty ∧
  (∀ (t : ℝ), ∀ x ∈ K, φ t x ∈ K) ∧
  ∃ U : Set E7,
    IsOpen U ∧
    K ⊆ U ∧
    (∀ x ∈ M, (∀ t : ℝ, φ t x ∈ U) → x ∈ K)

/-- Local 3D Weinstein Conjecture (Hryniewicz and Le Calvez, Conjecture 1.1): every compact,
nonempty, isolated invariant set `K` of a smooth Reeb flow on a smooth 3-manifold contains a
periodic orbit. -/
theorem main :
    ∀ (M : Set E7) (A R : E7 → E7) (φ : ℝ → E7 → E7) (K : Set E7),
      IsSmooth3Submanifold M →
      IsContactForm M A →
      IsReebVectorField M A R →
      IsReebFlow M R φ →
      IsIsolatedInvariantSet M φ K →
      ∃ p ∈ K, ∃ T : ℝ, 0 < T ∧ φ T p = p := by
  sorry

end OMA.S_local_3d_weinstein_conjecture_isolated_invariant_sets
