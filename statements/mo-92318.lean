import Mathlib

/-!
# Connected compacta with prescribed first Cech cohomology, and the Whitehead problem

Source: https://mathoverflow.net/questions/92318

The question asks how set theory bears on the Cech cohomology of connected non-metrizable compacta, and suggests that
questions about such spaces should reduce to combinatorial questions about uncountable abelian groups, as questions about
zero-dimensional compacta reduce to Boolean algebras. `main` proves a reduction of this kind.

For a compact Hausdorff space X the group `H1 X` of continuous maps to the circle modulo those that lift to ℝ is the first
Cech cohomology group with integer coefficients. For an abelian group A let `Dual A` be the compact space of homomorphisms
from A to ℝ/ℤ, with the topology of pointwise convergence. `main` states:
(1) for every torsion-free abelian group A the space `Dual A` is a connected compact Hausdorff space, its first cohomology is
A, it is path connected if and only if A is a Whitehead group, i.e. every extension of A by ℤ splits, and it is homeomorphic
to a product of circles if and only if A is free;
(2) hence the statement that all path connected spaces of this family are products of circles is equivalent to the statement
that every Whitehead group is free. By a theorem of Shelah the latter is independent of ZFC.
-/

namespace OMA.S_mo_92318

/-- The compact space (in fact group) of homomorphisms `A → ℝ/ℤ`, with the topology of pointwise convergence. -/
def Dual (A : Type) [AddCommGroup A] : AddSubgroup (A → UnitAddCircle) where
  carrier := {φ | ∀ a b, φ (a + b) = φ a + φ b}
  zero_mem' _ _ := (add_zero 0).symm
  add_mem' h h' a b := by simp only [Pi.add_apply, h a b, h' a b]; abel
  neg_mem' h a b := by simp only [Pi.neg_apply, h a b]; abel

/-- The maps to the circle which lift to `ℝ`. -/
def Liftable (X : Type) [TopologicalSpace X] : AddSubgroup C(X, UnitAddCircle) where
  carrier := {f | ∃ g : C(X, ℝ), ∀ x, f x = (g x : UnitAddCircle)}
  zero_mem' := ⟨0, fun _ => rfl⟩
  add_mem' := fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g + g', fun x => by
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply, h x, h' x, AddCircle.coe_add]⟩
  neg_mem' := fun ⟨g, h⟩ => ⟨-g, fun x => by
    rw [ContinuousMap.neg_apply, ContinuousMap.neg_apply, h x, AddCircle.coe_neg]⟩

/-- The first Cech cohomology of a compact Hausdorff space, as the group of homotopy classes of maps to the circle. -/
abbrev H1 (X : Type) [TopologicalSpace X] : Type := C(X, UnitAddCircle) ⧸ Liftable X

/-- Every extension `0 → ℤ → E → A → 0` of abelian groups splits. -/
def IsWhitehead (A : Type) [AddCommGroup A] : Prop :=
  ∀ (E : Type) [AddCommGroup E] (i : ℤ →+ E) (p : E →+ A), Function.Injective i → Function.Surjective p →
    (∀ e, p e = 0 ↔ ∃ k, i k = e) → ∃ s : A →+ E, ∀ a, p (s a) = a

/-- `X` is homeomorphic to a product of circles. -/
def IsTorus (X : Type) [TopologicalSpace X] : Prop := ∃ ι : Type, Nonempty (X ≃ₜ (ι → UnitAddCircle))

theorem main :
    (∀ (A : Type) [AddCommGroup A] [Module.IsTorsionFree ℤ A],
      CompactSpace (Dual A) ∧ T2Space (Dual A) ∧ ConnectedSpace (Dual A) ∧ Nonempty (H1 (Dual A) ≃+ A) ∧
      (PathConnectedSpace (Dual A) ↔ IsWhitehead A) ∧ (IsTorus (Dual A) ↔ Module.Free ℤ A)) ∧
    ((∀ (A : Type) [AddCommGroup A] [Module.IsTorsionFree ℤ A], PathConnectedSpace (Dual A) → IsTorus (Dual A)) ↔
      ∀ (A : Type) [AddCommGroup A], IsWhitehead A → Module.Free ℤ A) := by
  sorry

end OMA.S_mo_92318
