import Mathlib

/-!
# Fully dualizable algebras: the derived and the underived answer differ

Source: https://mathoverflow.net/questions/374140
Credit: @Kay0k1

The post asks for a derived analogue of the bestiary of 2-categories of 2-vector spaces, for the fully dualizable objects in it, and how
the derived and the underived bestiaries relate (Question 2).  main compares the fully dualizable objects on algebras.

Dictionary.  Let k be a field.
* Underived: in the 2-category of k-algebras, bimodules and bimodule maps, an algebra is fully dualizable if and only if it is finite
  dimensional and separable, that is, projective as a bimodule over itself.
* Derived: in the (oo,2)-category of (dg) k-algebras and complexes of bimodules, that is, of module categories and colimit preserving
  functors, an algebra is fully dualizable if and only if it is proper and smooth (Lurie, Toen).  For an ordinary algebra this means:
  it is finite dimensional, and it has a finite resolution by finitely generated projective bimodules.
main shows that the underived answer is contained in the derived one, that this is strict because of the Kronecker algebras (for m = 2
the algebra with the same derived category as the projective line), and that the derived answer still does not contain every finite
dimensional algebra: among the algebras in which each element is a scalar plus a nilpotent element it contains only the field k.
-/

namespace OMA.S_mo_374140

open TensorProduct MulOpposite

/-- An algebra as a bimodule over itself: the element a ⊗ b acts by x ↦ a x b. -/
noncomputable instance bimodule (k A : Type) [Field k] [Ring A] [Algebra k A] : Module (A ⊗[k] Aᵐᵒᵖ) A := instModuleTensorProductMop k A

/-- M has a resolution of length at most n by finitely generated projective R-modules. -/
def HasPerfectResolution (R : Type) [Ring R] : ℕ → ∀ (M : Type) [AddCommGroup M] [Module R M], Prop
  | 0, M, _, _ => Module.Finite R M ∧ Module.Projective R M
  | n + 1, M, _, _ => ∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P) (f : P →ₗ[R] M),
      Module.Finite R P ∧ Module.Projective R P ∧ Function.Surjective f ∧ HasPerfectResolution R n (LinearMap.ker f)

/-- Fully dualizable among algebras and bimodules: finite dimensional and separable. -/
def UnderivedFullyDualizable (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  Module.Finite k A ∧ Module.Projective (A ⊗[k] Aᵐᵒᵖ) A

/-- Fully dualizable among algebras and complexes of bimodules: proper and smooth. -/
def DerivedFullyDualizable (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  Module.Finite k A ∧ ∃ n, HasPerfectResolution (A ⊗[k] Aᵐᵒᵖ) n A

/-- The path algebra of the quiver with two vertices and m arrows from one to the other.  The element (a, b, v) is the upper triangular
matrix with diagonal entries a, b and with the vector v in the corner. -/
structure Kronecker (k : Type) (m : ℕ) : Type where
  a : k
  b : k
  v : Fin m → k

namespace Kronecker

variable {k : Type} [Field k] {m : ℕ}

instance : Zero (Kronecker k m) := ⟨⟨0, 0, 0⟩⟩
instance : One (Kronecker k m) := ⟨⟨1, 1, 0⟩⟩
instance : Add (Kronecker k m) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.v + y.v⟩⟩
instance : Neg (Kronecker k m) := ⟨fun x => ⟨-x.a, -x.b, -x.v⟩⟩
instance : SMul k (Kronecker k m) := ⟨fun c x => ⟨c * x.a, c * x.b, fun i => c * x.v i⟩⟩
/-- The product of upper triangular matrices. -/
instance : Mul (Kronecker k m) := ⟨fun x y => ⟨x.a * y.a, x.b * y.b, fun i => x.a * y.v i + x.v i * y.b⟩⟩


instance : Ring (Kronecker k m) where
  add_assoc x y z := by
    show (⟨(x.a + y.a) + z.a, (x.b + y.b) + z.b, fun i => (x.v i + y.v i) + z.v i⟩ : Kronecker k m) = ⟨x.a + (y.a + z.a), x.b + (y.b + z.b), fun i => x.v i + (y.v i + z.v i)⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩
  zero_add x := by
    show (⟨0 + x.a, 0 + x.b, fun i => 0 + x.v i⟩ : Kronecker k m) = ⟨x.a, x.b, fun i => x.v i⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩
  add_zero x := by
    show (⟨x.a + 0, x.b + 0, fun i => x.v i + 0⟩ : Kronecker k m) = ⟨x.a, x.b, fun i => x.v i⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩
  add_comm x y := by
    show (⟨x.a + y.a, x.b + y.b, fun i => x.v i + y.v i⟩ : Kronecker k m) = ⟨y.a + x.a, y.b + x.b, fun i => y.v i + x.v i⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩
  neg_add_cancel x := by
    show (⟨(-x.a) + x.a, (-x.b) + x.b, fun i => (-x.v i) + x.v i⟩ : Kronecker k m) = ⟨0, 0, fun i => 0⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib x y z := by
    show (⟨x.a * (y.a + z.a), x.b * (y.b + z.b), fun i => x.a * (y.v i + z.v i) + x.v i * (y.b + z.b)⟩ : Kronecker k m) = ⟨(x.a * y.a) + (x.a * z.a), (x.b * y.b) + (x.b * z.b), fun i => (x.a * y.v i + x.v i * y.b) + (x.a * z.v i + x.v i * z.b)⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩
  right_distrib x y z := by
    show (⟨(x.a + y.a) * z.a, (x.b + y.b) * z.b, fun i => (x.a + y.a) * z.v i + (x.v i + y.v i) * z.b⟩ : Kronecker k m) = ⟨(x.a * z.a) + (y.a * z.a), (x.b * z.b) + (y.b * z.b), fun i => (x.a * z.v i + x.v i * z.b) + (y.a * z.v i + y.v i * z.b)⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩
  zero_mul x := by
    show (⟨0 * x.a, 0 * x.b, fun i => 0 * x.v i + 0 * x.b⟩ : Kronecker k m) = ⟨0, 0, fun i => 0⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩
  mul_zero x := by
    show (⟨x.a * 0, x.b * 0, fun i => x.a * 0 + x.v i * 0⟩ : Kronecker k m) = ⟨0, 0, fun i => 0⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩
  mul_assoc x y z := by
    show (⟨(x.a * y.a) * z.a, (x.b * y.b) * z.b, fun i => (x.a * y.a) * z.v i + (x.a * y.v i + x.v i * y.b) * z.b⟩ : Kronecker k m) = ⟨x.a * (y.a * z.a), x.b * (y.b * z.b), fun i => x.a * (y.a * z.v i + y.v i * z.b) + x.v i * (y.b * z.b)⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩
  one_mul x := by
    show (⟨1 * x.a, 1 * x.b, fun i => 1 * x.v i + 0 * x.b⟩ : Kronecker k m) = ⟨x.a, x.b, fun i => x.v i⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩
  mul_one x := by
    show (⟨x.a * 1, x.b * 1, fun i => x.a * 0 + x.v i * 1⟩ : Kronecker k m) = ⟨x.a, x.b, fun i => x.v i⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩

instance : Module k (Kronecker k m) where
  one_smul x := by
    show (⟨1 * x.a, 1 * x.b, fun i => 1 * x.v i⟩ : Kronecker k m) = ⟨x.a, x.b, fun i => x.v i⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩
  mul_smul c d x := by
    show (⟨c * d * x.a, c * d * x.b, fun i => c * d * x.v i⟩ : Kronecker k m) = ⟨c * (d * x.a), c * (d * x.b), fun i => c * (d * x.v i)⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩
  smul_zero c := by
    show (⟨c * 0, c * 0, fun i => c * 0⟩ : Kronecker k m) = ⟨0, 0, fun i => 0⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩
  smul_add c x y := by
    show (⟨c * (x.a + y.a), c * (x.b + y.b), fun i => c * (x.v i + y.v i)⟩ : Kronecker k m) = ⟨(c * x.a) + (c * y.a), (c * x.b) + (c * y.b), fun i => (c * x.v i) + (c * y.v i)⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩
  add_smul c d x := by
    show (⟨(c + d) * x.a, (c + d) * x.b, fun i => (c + d) * x.v i⟩ : Kronecker k m) = ⟨(c * x.a) + (d * x.a), (c * x.b) + (d * x.b), fun i => (c * x.v i) + (d * x.v i)⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩
  zero_smul x := by
    show (⟨0 * x.a, 0 * x.b, fun i => 0 * x.v i⟩ : Kronecker k m) = ⟨0, 0, fun i => 0⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩

instance : Algebra k (Kronecker k m) :=
  Algebra.ofModule (fun c x y => by
    show (⟨(c * x.a) * y.a, (c * x.b) * y.b, fun i => (c * x.a) * y.v i + (c * x.v i) * y.b⟩ : Kronecker k m) = ⟨c * (x.a * y.a), c * (x.b * y.b), fun i => c * (x.a * y.v i + x.v i * y.b)⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩)
    (fun c x y => by
    show (⟨x.a * (c * y.a), x.b * (c * y.b), fun i => x.a * (c * y.v i) + x.v i * (c * y.b)⟩ : Kronecker k m) = ⟨c * (x.a * y.a), c * (x.b * y.b), fun i => c * (x.a * y.v i + x.v i * y.b)⟩
    rw [mk.injEq]; exact ⟨by ring, by ring, funext fun i => by ring⟩)

end Kronecker

theorem main :
    -- each algebra which is fully dualizable in the underived sense is so in the derived sense
    (∀ (k A : Type) [Field k] [Ring A] [Algebra k A], UnderivedFullyDualizable k A → DerivedFullyDualizable k A) ∧
    -- the Kronecker algebras are fully dualizable in the derived sense, with a resolution of length one, and not in the underived sense
    (∀ (k : Type) [Field k] (m : ℕ), 0 < m →
      DerivedFullyDualizable k (Kronecker k m) ∧
      HasPerfectResolution (Kronecker k m ⊗[k] (Kronecker k m)ᵐᵒᵖ) 1 (Kronecker k m) ∧
      ¬ UnderivedFullyDualizable k (Kronecker k m)) ∧
    -- a commutative algebra in which each element is a scalar plus a nilpotent element is fully dualizable in the derived sense
    -- only if it is the field itself
    (∀ (k A : Type) [Field k] [CommRing A] [Nontrivial A] [Algebra k A],
      (∀ a : A, ∃ c : k, IsNilpotent (a - algebraMap k A c)) → DerivedFullyDualizable k A → Function.Bijective (algebraMap k A)) ∧
    -- for example, the dual numbers are finite dimensional but not fully dualizable in either sense
    (∀ (k : Type) [Field k], Module.Finite k (DualNumber k) ∧ ¬ DerivedFullyDualizable k (DualNumber k) ∧
      ¬ UnderivedFullyDualizable k (DualNumber k)) := by
  sorry

end OMA.S_mo_374140
