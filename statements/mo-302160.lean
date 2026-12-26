import Mathlib

/-!
# The torsion of the first homology of a 3-manifold in four-space is a double

Source: https://mathoverflow.net/questions/302160

The post asks which closed 3-manifolds arise in four-space by ambient surgeries, and asks for an explanation of a comment:
the torsion subgroup T of H_1 of a closed 3-manifold in four-space contains each cyclic summand of prime power order an
even number of times. A closed connected 3-manifold M in the 4-sphere separates it in two pieces; by Mayer-Vietoris and
duality T is the direct sum of two subgroups (the classes which die in one piece or in the other) on each of which the
linking form of M vanishes.

`main` proves the algebraic part. (1) If a finite abelian group T with a nondegenerate symmetric form with values in the
circle R/Z is the direct sum of two isotropic subgroups U and V, then T is isomorphic to U times U; in every
decomposition of T into cyclic groups of prime power order, each order greater than one occurs an even number of times;
and if T is cyclic then T is trivial. (2) Conversely every double U times U of a finite abelian group is the cokernel of a
linking matrix with zero blocks on the diagonal, the matrix of a framed link whose two halves have zero framings and
zero linking numbers. The topological input is not formalized.
-/

namespace OMA.S_mo_302160

/-- A symmetric nondegenerate form with values in the circle, such as the linking form of a closed oriented 3-manifold on
the torsion of its first homology. -/
def LinkingForm {T : Type} [AddCommGroup T] (b : T →+ T →+ AddCircle (1 : ℝ)) : Prop :=
  (∀ x y, b x y = b y x) ∧ ∀ x, (∀ y, b x y = 0) → x = 0

/-- The form vanishes on the subgroup `U`. -/
def Isotropic {T : Type} [AddCommGroup T] (b : T →+ T →+ AddCircle (1 : ℝ)) (U : AddSubgroup T) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, b x y = 0

theorem main :
    (∀ (T : Type) [AddCommGroup T] [Finite T] (b : T →+ T →+ AddCircle (1 : ℝ)) (U V : AddSubgroup T),
      LinkingForm b → IsCompl U V → Isotropic b U → Isotropic b V →
      Nonempty (T ≃+ U × U) ∧
      (∀ (I : Type) [Fintype I] (p e : I → ℕ), (∀ i, (p i).Prime) →
        Nonempty (T ≃+ ((i : I) → ZMod (p i ^ e i))) →
        ∀ q k : ℕ, q.Prime → 0 < k → Even (Nat.card {i : I // p i = q ∧ e i = k})) ∧
      (IsAddCyclic T → Subsingleton T)) ∧
    (∀ (U : Type) [AddCommGroup U] [Finite U], ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (D : Matrix I I ℤ), D.det ≠ 0 ∧
      Nonempty (((I ⊕ I → ℤ) ⧸ LinearMap.range (Matrix.toLin' (Matrix.fromBlocks 0 D D.transpose 0))) ≃+
        U × U)) := by
  sorry

end OMA.S_mo_302160
