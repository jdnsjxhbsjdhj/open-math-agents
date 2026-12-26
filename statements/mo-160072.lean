import Mathlib

/-!
# Exterior products of admissible representations

Source: https://mathoverflow.net/questions/160072

Given an admissible representation `V` of `SL(n, ℝ)`, is it possible that its exterior square
`V ∧ V` fails to be admissible, even when `V` is irreducible?

We formalize continuous unitary representations of `SL(n, ℝ)` (`n ≥ 2`) on complex Hilbert spaces,
topological irreducibility (nonzero with no proper nonzero closed `SL(n, ℝ)`-invariant subspaces),
admissibility with respect to the standard maximal compact subgroup `SO(n) ≤ SL(n, ℝ)` (every
finite-dimensional continuous irreducible complex representation of `SO(n)` has finite-dimensional
`SO(n)`-intertwining space into `V`), and the equivariant Hilbert exterior square `V ∧ V`
(characterized up to unitary `SL(n, ℝ)`-equivalence by a dense alternating bilinear map with
determinantal inner product `⟪u₁ ∧ v₁, u₂ ∧ v₂⟫ = ⟪u₁, u₂⟫ ⟪v₁, v₂⟫ - ⟪u₁, v₂⟫ ⟪v₁, u₂⟫`).
-/

namespace OMA.S_mo_160072

/-- The special linear group `SL(n, ℝ)` with its standard subspace topology. -/
abbrev SLR (n : ℕ) : Type := Matrix.SpecialLinearGroup (Fin n) ℝ

/-- The standard maximal compact subgroup `SO(n) = { g ∈ SL(n, ℝ) | g gᵀ = I } ≤ SL(n, ℝ)`. -/
def SOR (n : ℕ) : Subgroup (SLR n) where
  carrier := { g : SLR n | g.1 * g.1.transpose = 1 }
  mul_mem' {a b} ha hb :=
    show (a.1 * b.1) * (a.1 * b.1).transpose = 1 from
      (congrArg ((a.1 * b.1) * ·) (Matrix.transpose_mul a.1 b.1)).trans
        ((Matrix.mul_assoc a.1 b.1 (b.1.transpose * a.1.transpose)).trans
          ((congrArg (a.1 * ·)
            ((Matrix.mul_assoc b.1 b.1.transpose a.1.transpose).symm.trans
              ((congrArg (· * a.1.transpose) hb).trans (Matrix.one_mul a.1.transpose)))).trans ha))
  one_mem' :=
    show (1 : Matrix (Fin n) (Fin n) ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ).transpose = 1 from
      (congrArg (1 * ·) Matrix.transpose_one).trans (Matrix.one_mul 1)
  inv_mem' {a} ha :=
    let hinv : (a⁻¹).1 = a.1.transpose :=
      (Matrix.mul_one (a⁻¹).1).symm.trans
        ((congrArg ((a⁻¹).1 * ·) ha.symm).trans
          ((Matrix.mul_assoc (a⁻¹).1 a.1 a.1.transpose).symm.trans
            ((congrArg (· * a.1.transpose)
              (congrArg Subtype.val (inv_mul_cancel a))).trans
              (Matrix.one_mul a.1.transpose))))
    show (a⁻¹).1 * (a⁻¹).1.transpose = 1 from
      (congrArg₂ (· * ·) hinv (congrArg Matrix.transpose hinv)).trans
        ((congrArg (a.1.transpose * ·) (Matrix.transpose_transpose a.1)).trans
          ((congrArg (· * a.1) hinv.symm).trans (congrArg Subtype.val (inv_mul_cancel a))))

/-- A strongly continuous unitary representation of a topological group `G` on a complex Hilbert
space `Carrier`. -/
structure HilbertUnitaryRep (G : Type) [Group G] [TopologicalSpace G] where
  Carrier : Type
  [normedAddCommGroup : NormedAddCommGroup Carrier]
  [innerProductSpace : InnerProductSpace ℂ Carrier]
  [completeSpace : CompleteSpace Carrier]
  act : G →* (Carrier ≃ₗᵢ[ℂ] Carrier)
  continuous_act : ∀ v : Carrier, Continuous (fun g : G => act g v)

instance instRepNormedAddCommGroup {G : Type} [Group G] [TopologicalSpace G]
    (π : HilbertUnitaryRep G) : NormedAddCommGroup π.Carrier := π.normedAddCommGroup

instance instRepInnerProductSpace {G : Type} [Group G] [TopologicalSpace G]
    (π : HilbertUnitaryRep G) : InnerProductSpace ℂ π.Carrier := π.innerProductSpace

instance instRepCompleteSpace {G : Type} [Group G] [TopologicalSpace G]
    (π : HilbertUnitaryRep G) : CompleteSpace π.Carrier := π.completeSpace

/-- A unitary representation `π` is topologically irreducible if its carrier is nontrivial and its
only closed `G`-invariant subspaces are `⊥` and `⊤`. -/
def IsTopologicallyIrreducible {G : Type} [Group G] [TopologicalSpace G]
    (π : HilbertUnitaryRep G) : Prop :=
  Nontrivial π.Carrier ∧
    ∀ W : Submodule ℂ π.Carrier,
      IsClosed (W : Set π.Carrier) →
        (∀ (g : G) (w : π.Carrier), w ∈ W → π.act g w ∈ W) →
          W = ⊥ ∨ W = ⊤

/-- A continuous finite-dimensional irreducible complex representation of a topological group
`K`. -/
structure FiniteDimIrredRep (K U : Type) [Group K] [TopologicalSpace K]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] where
  act : K →* (U →ₗ[ℂ] U)
  continuous_act : ∀ u : U, Continuous (fun k : K => act k u)
  nontrivial : Nontrivial U
  irreducible :
    ∀ W : Submodule ℂ U,
      (∀ (k : K) (w : U), w ∈ W → act k w ∈ W) →
        W = ⊥ ∨ W = ⊤

/-- The space `Hom_{SO(n)}(U, π)` of `SO(n)`-equivariant `ℂ`-linear maps from a finite-dimensional
irreducible `SO(n)`-representation `(U, σ)` into `π` (automatically continuous since `U` is
finite-dimensional). -/
def intertwiningSpace {n : ℕ} {U : Type}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    (σ : FiniteDimIrredRep (SOR n) U) (π : HilbertUnitaryRep (SLR n)) :
    Submodule ℂ (U →ₗ[ℂ] π.Carrier) where
  carrier := { T : U →ₗ[ℂ] π.Carrier |
    ∀ (k : SOR n) (u : U), T (σ.act k u) = π.act k.1 (T u) }
  add_mem' {T₁ T₂} h₁ h₂ k u :=
    (congrArg₂ (· + ·) (h₁ k u) (h₂ k u)).trans (map_add (π.act k.1) (T₁ u) (T₂ u)).symm
  zero_mem' k _ := (map_zero (π.act k.1)).symm
  smul_mem' c {T} h k u :=
    (congrArg (c • ·) (h k u)).trans (map_smul (π.act k.1) c (T u)).symm

/-- A representation `π` of `SL(n, ℝ)` is admissible if every continuous finite-dimensional
irreducible complex representation of the maximal compact subgroup `SO(n)` occurs with finite
multiplicity in `π|_{SO(n)}`. -/
def IsAdmissible {n : ℕ} (π : HilbertUnitaryRep (SLR n)) : Prop :=
  ∀ (U : Type) [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    (σ : FiniteDimIrredRep (SOR n) U),
    Module.Finite ℂ (intertwiningSpace σ π)

/-- `πW` is the `SL(n, ℝ)`-equivariant Hilbert exterior square `π ∧ π` of `π`. -/
def IsHilbertExteriorSquare {n : ℕ} (π πW : HilbertUnitaryRep (SLR n)) : Prop :=
  ∃ wedge : π.Carrier →ₗ[ℂ] π.Carrier →ₗ[ℂ] πW.Carrier,
    (∀ v : π.Carrier, wedge v v = 0) ∧
      (∀ u₁ v₁ u₂ v₂ : π.Carrier,
        inner ℂ (wedge u₁ v₁) (wedge u₂ v₂) =
          inner ℂ u₁ u₂ * inner ℂ v₁ v₂ - inner ℂ u₁ v₂ * inner ℂ v₁ u₂) ∧
      Dense ((Submodule.span ℂ { w : πW.Carrier | ∃ u v : π.Carrier, w = wedge u v }) :
        Set πW.Carrier) ∧
      (∀ (g : SLR n) (u v : π.Carrier),
        πW.act g (wedge u v) = wedge (π.act g u) (π.act g v))

/-- MathOverflow 160072: there exists `n ≥ 2` and a topologically irreducible admissible unitary
representation `V` of `SL(n, ℝ)` whose exterior square `V ∧ V` is not admissible. -/
theorem main :
    ∃ n : ℕ, 2 ≤ n ∧
      ∃ π πW : HilbertUnitaryRep (SLR n),
        IsTopologicallyIrreducible π ∧
          IsAdmissible π ∧
          IsHilbertExteriorSquare π πW ∧
          ¬ IsAdmissible πW := by
  sorry

end OMA.S_mo_160072
