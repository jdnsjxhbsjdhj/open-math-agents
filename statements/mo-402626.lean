import Mathlib

namespace OMA.S_mo_402626

open scoped ContDiff

/-- Data for gluing a complex manifold out of charts `U i`, open in a complex vector space `E`:
the overlap of chart `i` with chart `j` is `D i j`, seen in chart `i`, and `φ i j` is the
change of coordinates from chart `i` to chart `j`. -/
structure Gluing (ι : Type) (E : Type*) where
  U : ι → Set E
  D : ι → ι → Set E
  φ : ι → ι → E → E

/-- The gluing data define a (Hausdorff) complex manifold. -/
structure IsComplexManifold {ι : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Gluing ι E) : Prop where
  isOpen : ∀ i j, IsOpen (A.D i j)
  self : ∀ i, A.D i i = A.U i
  subset : ∀ i j, A.D i j ⊆ A.U i
  holomorphic : ∀ i j, ContDiffOn ℂ ∞ (A.φ i j) (A.D i j)
  mapsTo : ∀ i j, Set.MapsTo (A.φ i j) (A.D i j) (A.D j i)
  refl : ∀ i, ∀ x ∈ A.U i, A.φ i i x = x
  cocycle : ∀ i j k, ∀ x ∈ A.D i j, A.φ i j x ∈ A.D j k →
    x ∈ A.D i k ∧ A.φ j k (A.φ i j x) = A.φ i k x
  separated : ∀ i j, ∀ x ∈ A.U i, ∀ y ∈ A.U j, ¬ (x ∈ A.D i j ∧ A.φ i j x = y) →
    ∃ V W : Set E, IsOpen V ∧ IsOpen W ∧ x ∈ V ∧ y ∈ W ∧
      ∀ z ∈ V ∩ A.D i j, A.φ i j z ∉ W

/-- A holomorphic symplectic form on the glued manifold: in each chart a closed nondegenerate
holomorphic 2-form, and the changes of coordinates respect these forms. -/
structure IsSymplectic {ι : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Gluing ι E) (Ω : ι → E → E [⋀^Fin 2]→L[ℂ] ℂ) : Prop where
  holomorphic : ∀ i, ContDiffOn ℂ ∞ (Ω i) (A.U i)
  closed : ∀ i, ∀ x ∈ A.U i, extDeriv (Ω i) x = 0
  nondegenerate : ∀ i, ∀ x ∈ A.U i, ∀ v, (∀ w, Ω i x ![v, w] = 0) → v = 0
  compatible : ∀ i j, ∀ x ∈ A.D i j, ∀ v w,
    Ω j (A.φ i j x) ![fderiv ℂ (A.φ i j) x v, fderiv ℂ (A.φ i j) x w] = Ω i x ![v, w]

/-- A biholomorphism between glued manifolds, given chart by chart. -/
structure IsBiholomorphism {ι : Type} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : Gluing ι E) (B : Gluing ι F) (f : ι → E → F) : Prop where
  holomorphic : ∀ i, ContDiffOn ℂ ∞ (f i) (A.U i)
  mapsTo : ∀ i, Set.MapsTo (f i) (A.U i) (B.U i)
  inverse : ∀ i, ∃ g : F → E, ContDiffOn ℂ ∞ g (B.U i) ∧ Set.MapsTo g (B.U i) (A.U i) ∧
    (∀ x ∈ A.U i, g (f i x) = x) ∧ ∀ y ∈ B.U i, f i (g y) = y
  overlap : ∀ i j, ∀ x ∈ A.U i, (x ∈ A.D i j ↔ f i x ∈ B.D i j)
  compatible : ∀ i j, ∀ x ∈ A.D i j, f j (A.φ i j x) = B.φ i j (f i x)

section
variable {ι : Type} {Q P : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- The charts of `A` are adapted to a Lagrangian submanifold `X`: in every chart `X` is the
locus `p = 0`, and the symplectic form vanishes on the tangent spaces of `X`. (Half the
dimension is the hypothesis `finrank Q = finrank P` in the theorem.) -/
structure IsLagrangianZeroLocus (A : Gluing ι (Q × P))
    (Ω : ι → Q × P → (Q × P) [⋀^Fin 2]→L[ℂ] ℂ) : Prop where
  locus : ∀ i j, ∀ x ∈ A.D i j, ((A.φ i j x).2 = 0 ↔ x.2 = 0)
  isotropic : ∀ i q, (q, (0 : P)) ∈ A.U i → ∀ a b : Q,
    Ω i (q, 0) ![(a, 0), (b, 0)] = 0

/-- The submanifold `X = {p = 0}`, with the induced charts. -/
def zeroLocus (A : Gluing ι (Q × P)) : Gluing ι Q where
  U i := {q | (q, (0 : P)) ∈ A.U i}
  D i j := {q | (q, (0 : P)) ∈ A.D i j}
  φ i j q := (A.φ i j (q, 0)).1

/-- The total space of the cotangent bundle of a glued manifold: covectors are transported by
the transpose of the derivative of the inverse change of coordinates. -/
noncomputable def cotangent (X : Gluing ι Q) : Gluing ι (Q × (Q →L[ℂ] ℂ)) where
  U i := {y | y.1 ∈ X.U i}
  D i j := {y | y.1 ∈ X.D i j}
  φ i j y := (X.φ i j y.1, y.2.comp (fderiv ℂ (X.φ j i) (X.φ i j y.1)))

/-- The canonical symplectic form `Σ dqᵢ ∧ dξᵢ` of a cotangent bundle, in a chart. -/
noncomputable def canonicalForm (v w : Q × (Q →L[ℂ] ℂ)) : ℂ := w.2 v.1 - v.2 w.1

/-- The fibre over `t` of a manifold glued from open sets in `ℂ × E`, when the changes of
coordinates preserve the first coordinate. -/
def fibre {E : Type*} (T : Gluing ι (ℂ × E)) (t : ℂ) : Gluing ι E where
  U i := {x | (t, x) ∈ T.U i}
  D i j := {x | (t, x) ∈ T.D i j}
  φ i j x := (T.φ i j (t, x)).2

end

/-- **Holomorphic symplectic deformation to the normal cone.** Let `(M, Ω)` be a holomorphic
symplectic manifold and `X` a Lagrangian submanifold. There is a complex manifold `T` with a
holomorphic submersion to `ℂ` and a relative symplectic form `σ`, holomorphic on all of `T`, with

* the fibre over every `t ≠ 0` is `M`, with symplectic form `Ω / t`;
* the fibre over `0` is the normal bundle of `X` and is isomorphic, with its symplectic form,
  to the cotangent bundle of `X` with its canonical symplectic form;
* `X × ℂ` sits in `T`, as `X` in every fibre `t ≠ 0` and as the zero section over `t = 0`.

Neither compactness of `X` nor the existence of a contraction of `X` is needed. -/
theorem main : ∀ {ι : Type} {Q P : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [FiniteDimensional ℂ Q] [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P],
    Module.finrank ℂ Q = Module.finrank ℂ P →
    ∀ M : Gluing ι (Q × P), IsComplexManifold M →
    ∀ Ω : ι → Q × P → (Q × P) [⋀^Fin 2]→L[ℂ] ℂ, IsSymplectic M Ω → IsLagrangianZeroLocus M Ω →
    ∃ (T : Gluing ι (ℂ × (Q × P)))
      (σ : ι → ℂ → Q × P → (Q × P) [⋀^Fin 2]→L[ℂ] ℂ)
      (κ : ι → Q × P → Q × (Q →L[ℂ] ℂ)),
      -- `T` is a complex manifold over `ℂ`
      IsComplexManifold T ∧
      (∀ i j, ∀ x ∈ T.D i j, (T.φ i j x).1 = x.1) ∧
      -- `σ` is holomorphic on `T` and symplectic on every fibre
      (∀ i, ContDiffOn ℂ ∞ (fun x : ℂ × (Q × P) => σ i x.1 x.2) (T.U i)) ∧
      (∀ t, IsComplexManifold (fibre T t) ∧ IsSymplectic (fibre T t) fun i => σ i t) ∧
      -- `X × ℂ` is contained in `T`
      (∀ i t q, (t, (q, (0 : P))) ∈ T.U i ↔ (q, (0 : P)) ∈ M.U i) ∧
      -- the fibres over `t ≠ 0`
      (∀ t : ℂ, t ≠ 0 →
        IsBiholomorphism (fibre T t) M (fun _ x => (x.1, t • x.2)) ∧
        ∀ i, ∀ x ∈ (fibre T t).U i, ∀ v w : Q × P,
          Ω i (x.1, t • x.2) ![(v.1, t • v.2), (w.1, t • w.2)] = t * σ i t x ![v, w]) ∧
      -- the fibre over `0` is the normal bundle of `X`
      (∀ i j, ∀ x ∈ (fibre T 0).D i j, (fibre T 0).φ i j x =
        ((M.φ i j (x.1, 0)).1, (fderiv ℂ (M.φ i j) (x.1, 0) (0, x.2)).2)) ∧
      -- and it is symplectomorphic to the cotangent bundle of `X`
      IsComplexManifold (cotangent (zeroLocus M)) ∧
      IsBiholomorphism (fibre T 0) (cotangent (zeroLocus M)) κ ∧
      (∀ i q, (q, (0 : P)) ∈ M.U i → κ i (q, 0) = (q, 0)) ∧
      ∀ i, ∀ x ∈ (fibre T 0).U i, ∀ v w : Q × P,
        canonicalForm (fderiv ℂ (κ i) x v) (fderiv ℂ (κ i) x w) = σ i 0 x ![v, w] := by
  sorry

end OMA.S_mo_402626
