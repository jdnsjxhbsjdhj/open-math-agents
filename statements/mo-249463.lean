import Mathlib

/-!
# A complete linear identity for the alternative Young symmetrizer

Source: https://mathoverflow.net/questions/249463
Credit: @treybeathard-jpg

Over characteristic zero, embed the row symmetric powers in the tensor
power by averaging row permutations. Under this embedding the image asked
for is the image of the unnormalized row symmetrizer after the column
antisymmetrizer, since the normalizing factors are invertible.

The linear identity comes from a finite rational system depending only
on the Young diagram. Form the group-ring Young element Y and solve
Y Q Y = Y by rational row reduction in the permutation basis. The
system always has a solution, and every solution gives the identity
(Y Q - 1)v = 0. Its kernel is exactly the requested image, including for
arbitrary dimension. The signed exchanges from conjugate diagrams give
a more local description known as signed row Garnir relations.
-/

namespace OMA.S_mo_249463

open scoped TensorProduct

universe u v

abbrev CellPerm (μ : YoungDiagram) := Equiv.Perm ↥μ.cells

abbrev Tensor (k : Type u) (V : Type v) [Field k] [AddCommGroup V] [Module k V]
    (μ : YoungDiagram) := ⨂[k] _ : ↥μ.cells, V

noncomputable def young (μ : YoungDiagram) : MonoidAlgebra ℚ (CellPerm μ) := by
  classical
  exact
    (∑ r ∈ Finset.univ.filter (fun r : CellPerm μ => ∀ c, (r c).1.1 = c.1.1),
      MonoidAlgebra.single r (1 : ℚ)) *
    (∑ s ∈ Finset.univ.filter (fun s : CellPerm μ => ∀ c, (s c).1.2 = c.1.2),
      MonoidAlgebra.single s (((Equiv.Perm.sign s : ℤ) : ℚ)))

noncomputable def tensorPerm (k : Type u) (V : Type v) [Field k] [AddCommGroup V]
    [Module k V] (μ : YoungDiagram) : CellPerm μ →* Module.End k (Tensor k V μ) where
  toFun σ := (PiTensorProduct.reindex k (fun _ : ↥μ.cells => V) σ).toLinearMap
  map_one' := by
    ext v
    change PiTensorProduct.reindex k (fun _ : ↥μ.cells => V) 1
      (PiTensorProduct.tprod k v) = PiTensorProduct.tprod k v
    rw [PiTensorProduct.reindex_tprod]
    rfl
  map_mul' σ τ := by
    ext v
    change PiTensorProduct.reindex k (fun _ : ↥μ.cells => V) (σ * τ)
      (PiTensorProduct.tprod k v) = PiTensorProduct.reindex k (fun _ : ↥μ.cells => V) σ
        (PiTensorProduct.reindex k (fun _ : ↥μ.cells => V) τ (PiTensorProduct.tprod k v))
    simp only [PiTensorProduct.reindex_tprod]
    rfl

noncomputable def tensorAction (k : Type u) (V : Type v) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (μ : YoungDiagram) :
    MonoidAlgebra ℚ (CellPerm μ) →+* Module.End k (Tensor k V μ) :=
  MonoidAlgebra.liftNCRingHom
    ((algebraMap k (Module.End k (Tensor k V μ))).comp (algebraMap ℚ k))
    (tensorPerm k V μ) (by
      intro q σ
      exact Algebra.commutes (algebraMap ℚ k q) (tensorPerm k V μ σ))

noncomputable def equation (μ : YoungDiagram) :
    MonoidAlgebra ℚ (CellPerm μ) →ₗ[ℚ] MonoidAlgebra ℚ (CellPerm μ) :=
  (LinearMap.mulLeft ℚ (young μ)).comp (LinearMap.mulRight ℚ (young μ))

/-- A coefficient computation on the permutation group gives a complete
identity on the image of the tensor Young operator. -/
theorem main : ∀ μ : YoungDiagram,
    (∃ q, equation μ q = young μ) ∧
    ∀ q, equation μ q = young μ →
      ∀ (k : Type u) (V : Type v) [Field k] [CharZero k] [AddCommGroup V] [Module k V],
        LinearMap.range (tensorAction k V μ (young μ)) =
        LinearMap.ker (tensorAction k V μ (young μ * q - 1)) := by
  sorry

end OMA.S_mo_249463
