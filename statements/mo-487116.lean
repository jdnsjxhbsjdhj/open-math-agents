import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.CompactOpen

open scoped ContDiff Pointwise

/-!
# Space of singular geodesics in symmetric spaces of higher rank

Source: https://mathoverflow.net/questions/487116

For `n ≥ 2`, let `G = SL(n + 1, ℝ)` and `K = SO(n + 1)`, and let `𝕏_n = G / K` be the associated
Riemannian symmetric space of non-compact type and rank `r = n`, endowed with the `G`-invariant
metric induced by the Killing form on `𝔰𝔩(n + 1, ℝ)`. Following Eberlein (Proposition 2.11.1), a
geodesic in `𝕏_n` is regular if and only if it is contained in a unique `n`-flat, and singular
otherwise. This formalizes whether the space of oriented singular geodesics in `𝕏_n` (as a
subspace of the space of oriented geodesics `𝒢(𝕏_n)`) is a smooth manifold or can be represented
as a homogeneous space `G / H`.
-/

namespace OMA.S_mo_487116

/-- Square real matrices of size `(n + 1) × (n + 1)`. -/
abbrev Mat (n : ℕ) : Type :=
  Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ

/-- The special linear group `G = SL(n + 1, ℝ)` with its matrix subspace topology. -/
abbrev SL (n : ℕ) : Type :=
  Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ

instance instTopSL (n : ℕ) : TopologicalSpace (SL n) :=
  TopologicalSpace.induced (fun g : SL n => (g : Mat n)) inferInstance

instance instContMulSL (n : ℕ) : ContinuousMul (SL n) :=
  ⟨continuous_induced_rng.mpr
    ((continuous_induced_dom.comp continuous_fst).mul
      (continuous_induced_dom.comp continuous_snd))⟩

/-- The maximal compact subgroup `K = SO(n + 1) ≤ SL(n + 1, ℝ)`. -/
def specialOrthogonal (n : ℕ) : Subgroup (SL n) where
  carrier := {k | (k : Mat n).transpose * (k : Mat n) = 1}
  one_mem' := (congr_arg (· * (1 : Mat n)) Matrix.transpose_one).trans (one_mul 1)
  mul_mem' {a b} ha hb :=
    Eq.trans
      (congr_arg (· * ((a : Mat n) * (b : Mat n))) (Matrix.transpose_mul (a : Mat n) (b : Mat n)))
      ((Matrix.mul_assoc _ _ _).trans
        ((congr_arg ((b : Mat n).transpose * ·)
          ((Matrix.mul_assoc _ _ _).symm.trans ((congr_arg (· * (b : Mat n)) ha).trans
            (one_mul _)))).trans hb))
  inv_mem' {a} ha :=
    have hmul : (a : Mat n) * ((a⁻¹ : SL n) : Mat n) = 1 :=
      (Matrix.SpecialLinearGroup.coe_mul a a⁻¹).symm.trans
        ((congr_arg (fun g : SL n => (g : Mat n)) (mul_inv_cancel a)).trans
          Matrix.SpecialLinearGroup.coe_one)
    have hR : (a : Mat n) * (a : Mat n).transpose = 1 := mul_eq_one_comm.mpr ha
    have hinv : ((a⁻¹ : SL n) : Mat n) = (a : Mat n).transpose :=
      (left_inv_eq_right_inv ha hmul).symm
    (congr_arg₂ (· * ·) (congr_arg Matrix.transpose hinv) hinv).trans
      ((congr_arg (· * (a : Mat n).transpose) (Matrix.transpose_transpose (a : Mat n))).trans hR)

/-- The symmetric space `𝕏_n = SL(n + 1, ℝ) / SO(n + 1)` with its quotient topology. -/
abbrev SymSpace (n : ℕ) : Type :=
  SL n ⧸ specialOrthogonal n

/-- Canonical coset projection `g ↦ g K` from `SL(n + 1, ℝ)` to `𝕏_n`. -/
def symCoset {n : ℕ} (g : SL n) : SymSpace n :=
  QuotientGroup.mk g

/-- Cartan subspace `𝔭_n = {X ∈ 𝔰𝔩(n + 1, ℝ) | Xᵀ = X}` of symmetric zero-trace matrices. -/
def cartanP (n : ℕ) : Set (Mat n) :=
  {X | X.IsSymm ∧ X.trace = 0}

/-- The Killing form `B(X, Y) = 2 (n + 1) tr(X Y)` on `𝔰𝔩(n + 1, ℝ)`. -/
noncomputable def killingForm (n : ℕ) (X Y : Mat n) : ℝ :=
  2 * ((n : ℝ) + 1) * (X * Y).trace

/-- A complete unit-speed geodesic `γ : ℝ → 𝕏_n` for the Killing-form metric:
`γ(t) = g exp(t X) K` with `g ∈ SL(n + 1, ℝ)`, `X ∈ 𝔭_n`, and `B(X, X) = 1`. -/
def IsUnitGeodesic {n : ℕ} (γ : C(ℝ, SymSpace n)) : Prop :=
  ∃ (g : SL n) (X : Mat n),
    X ∈ cartanP n ∧
    killingForm n X X = 1 ∧
    ∀ t : ℝ, ∃ e : SL n,
      (e : Mat n) = NormedSpace.exp (t • X) ∧ γ t = symCoset (g * e)

/-- Unit-speed geodesics `γ ∈ C(ℝ, 𝕏_n)`, topologized via the compact-open topology. -/
abbrev UnitGeodesic (n : ℕ) : Type :=
  {γ : C(ℝ, SymSpace n) // IsUnitGeodesic γ}

/-- Equivalence of unit-speed geodesics representing the same oriented geodesic in `𝕏_n`. -/
def orientedGeodSetoid (n : ℕ) : Setoid (UnitGeodesic n) where
  r γ₁ γ₂ := ∃ s : ℝ, ∀ t : ℝ, γ₂.1 t = γ₁.1 (t + s)
  iseqv :=
    ⟨fun γ => ⟨0, fun t => congr_arg γ.1 (add_zero t).symm⟩,
     fun {γ₁ _} ⟨s, hs⟩ =>
       ⟨-s, fun t => (congr_arg γ₁.1 (neg_add_cancel_right t s)).symm.trans (hs (t + -s)).symm⟩,
     fun {γ₁ _ _} ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ =>
       ⟨s₂ + s₁, fun t =>
         (h₂ t).trans ((h₁ (t + s₂)).trans (congr_arg γ₁.1 (add_assoc t s₂ s₁)))⟩⟩

/-- The space `𝒢(𝕏_n)` of oriented geodesics in `𝕏_n` with its quotient topology. -/
abbrev OrientedGeodesics (n : ℕ) : Type :=
  Quotient (orientedGeodSetoid n)

/-- Left action of `g ∈ SL(n + 1, ℝ)` on `C(ℝ, 𝕏_n)` by isometries of `𝕏_n`. -/
def smulCurve {n : ℕ} (g : SL n) (γ : C(ℝ, SymSpace n)) : C(ℝ, SymSpace n) :=
  (ContinuousMap.mk (fun x : SymSpace n => g • x) (continuous_const_smul g)).comp γ

/-- Left action of `G = SL(n + 1, ℝ)` on the space `𝒢(𝕏_n)` of oriented geodesics. -/
def geodSmul {n : ℕ} (g : SL n) : OrientedGeodesics n → OrientedGeodesics n :=
  Quotient.map'
    (fun γ : UnitGeodesic n =>
      (⟨smulCurve g γ.1,
        Exists.elim γ.2 fun h hh => Exists.elim hh fun X hX =>
          ⟨g * h, X, hX.1, hX.2.1, fun t =>
            Exists.elim (hX.2.2 t) fun e he =>
              ⟨e, he.1, (congr_arg (fun x : SymSpace n => g • x) he.2).trans
                (congr_arg symCoset (mul_assoc g h e).symm)⟩⟩⟩ : UnitGeodesic n))
    (fun _ _ hrel =>
      Exists.elim hrel fun s hs =>
        ⟨s, fun t => congr_arg (fun x : SymSpace n => g • x) (hs t)⟩)

/-- A maximal flat (`n`-flat) in `𝕏_n`: a totally geodesic flat submanifold `g exp(𝔞) K` for an
`n`-dimensional abelian subspace `𝔞 ⊆ 𝔭_n` and `g ∈ SL(n + 1, ℝ)`. -/
def IsMaximalFlat (n : ℕ) (F : Set (SymSpace n)) : Prop :=
  ∃ (g : SL n) (a : Submodule ℝ (Mat n)),
    (a : Set (Mat n)) ⊆ cartanP n ∧
    (∀ X ∈ a, ∀ Y ∈ a, X * Y = Y * X) ∧
    Module.finrank ℝ a = n ∧
    F = {x | ∃ X ∈ a, ∃ e : SL n, (e : Mat n) = NormedSpace.exp X ∧ x = symCoset (g * e)}

/-- Containment of an oriented geodesic `c ∈ 𝒢(𝕏_n)` in a subset `F ⊆ 𝕏_n`. -/
def GeodContainedIn {n : ℕ} (c : OrientedGeodesics n) (F : Set (SymSpace n)) : Prop :=
  ∀ γ : UnitGeodesic n, Quotient.mk (orientedGeodSetoid n) γ = c → Set.range γ.1 ⊆ F

/-- Eberlein Proposition 2.11.1: an oriented geodesic in `𝕏_n` is regular iff it is contained in
a unique `n`-flat of `𝕏_n`. -/
def IsRegularGeodesic {n : ℕ} (c : OrientedGeodesics n) : Prop :=
  ∃! F : Set (SymSpace n), IsMaximalFlat n F ∧ GeodContainedIn c F

/-- The space of oriented singular geodesics in `𝕏_n` with its subspace topology in `𝒢(𝕏_n)`. -/
abbrev SingularGeodesics (n : ℕ) : Type :=
  {c : OrientedGeodesics n // ¬ IsRegularGeodesic c}

/-- Existence of a smooth (`C^∞`) manifold structure on the space of oriented singular geodesics
in `𝕏_n` compatible with its topology. -/
def AdmitsSmoothManifoldStructure (n : ℕ) : Prop :=
  ∃ (d : ℕ) (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) (SingularGeodesics n)),
    @IsManifold ℝ _ (EuclideanSpace ℝ (Fin d)) _ _ (EuclideanSpace ℝ (Fin d)) _
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) ∞ (SingularGeodesics n) _ cs

/-- Representation of the space of oriented singular geodesics in `𝕏_n` as a homogeneous space
`G / H` of `G = SL(n + 1, ℝ)`. -/
def IsHomogeneousSpaceOfSL (n : ℕ) : Prop :=
  ∃ (H : Subgroup (SL n)) (e : (SL n ⧸ H) ≃ₜ SingularGeodesics n),
    ∀ (g : SL n) (q : SL n ⧸ H), (e (g • q)).1 = geodSmul g (e q).1

/-- For every `n ≥ 2`, is the space of oriented singular geodesics in the rank-`n` symmetric
space `𝕏_n = SL(n + 1, ℝ) / SO(n + 1)` a smooth manifold, or representable as a homogeneous
space `G / H` of `G = SL(n + 1, ℝ)`? -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      AdmitsSmoothManifoldStructure n ∨ IsHomogeneousSpaceOfSL n := by
  sorry

end OMA.S_mo_487116
