import Mathlib

/-!
# Three-manifolds given by abstract open books

Source: https://mathoverflow.net/questions/397038

The post starts with an abstract open book `(Σ, φ)` and asks for good examples in which the resulting 3-manifold (the
boundary of the Lefschetz fibration) can be recognized as a familiar one, such as a Seifert fibered space or a Brieskorn
sphere. Here this is done on the level of the fundamental group, for three families of open books.

Conventions. The page `Σ` has nonempty boundary and the base point lies on one boundary component. The group `F` is the
fundamental group of `Σ`, which is free, and `J` is the set of the other boundary components. For each `j : J` an arc `c_j`
from the base point to the component `j` is fixed. A diffeomorphism `φ` which is the identity on the boundary acts on `F`
by an automorphism, and `φ(c_j) = w_j c_j` with `w_j` in `F`. These are the fields `aut` and `arc` of `Monodromy F J`.
By van Kampen, the 3-manifold of the open book has as fundamental group the quotient of `F` by the relations `φ(x) = x`
and `w_j = 1`, which is `Monodromy.bookGroup`. This description is the definition used here.

`main` treats the annulus, the disc with `k` holes and all products of boundary twists (Seifert fibered spaces with `k + 1`
marked fibers), and the torus with one hole and the powers of the product of the two standard Dehn twists
(the Brieskorn manifolds of type `(2, 3, n)`).
-/

namespace OMA.S_mo_397038

open scoped commutatorElement

/-- The action of a mapping class on the fundamental group `F` of the page and on the arcs to the boundary components `J`:
the arc `c_j` is mapped to `arc j * c_j`. -/
structure Monodromy (F J : Type) [Group F] where
  aut : MulAut F
  arc : J → F

namespace Monodromy

variable {F J : Type} [Group F]

/-- Composition of mapping classes, `(f * g) c = f (g c)`. -/
instance : Group (Monodromy F J) where
  mul f g := ⟨f.aut * g.aut, fun j => f.aut (g.arc j) * f.arc j⟩
  one := ⟨1, fun _ => 1⟩
  inv f := ⟨f.aut⁻¹, fun j => f.aut⁻¹ (f.arc j)⁻¹⟩
  mul_assoc f g h := congrArg₂ Monodromy.mk (mul_assoc f.aut g.aut h.aut) (funext fun j => by
    change f.aut (g.aut (h.arc j)) * (f.aut (g.arc j) * f.arc j) = f.aut (g.aut (h.arc j) * g.arc j) * f.arc j
    rw [map_mul, mul_assoc])
  one_mul f := congrArg₂ Monodromy.mk (one_mul f.aut) (funext fun j => mul_one (f.arc j))
  mul_one f := congrArg₂ Monodromy.mk (mul_one f.aut) (funext fun j => by
    change f.aut 1 * f.arc j = f.arc j
    rw [map_one, one_mul])
  inv_mul_cancel f := congrArg₂ Monodromy.mk (inv_mul_cancel f.aut) (funext fun j => by
    change f.aut⁻¹ (f.arc j) * f.aut⁻¹ (f.arc j)⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one])

/-- The relations `φ(x) = x` for loops and `φ(c_j) = c_j` for arcs. -/
def relators (f : Monodromy F J) : Set F := {y | (∃ x, y = f.aut x * x⁻¹) ∨ ∃ j, y = f.arc j}

/-- The fundamental group of the 3-manifold with this open book. -/
abbrev bookGroup (f : Monodromy F J) : Type := F ⧸ Subgroup.normalClosure f.relators

end Monodromy

/-! ### The disc with `k` holes -/

/-- The loop around all holes, parallel to the outer boundary. The generator `i` is the loop around the hole `i`. -/
def outerLoop (k : ℕ) : FreeGroup (Fin k) := (List.ofFn fun i : Fin k => FreeGroup.of i).prod

/-- The Dehn twist along a curve around the hole `i`. It fixes all loops and changes only the arc to this hole. -/
def holeTwist {k : ℕ} (i : Fin k) : Monodromy (FreeGroup (Fin k)) (Fin k) :=
  ⟨1, fun j => if j = i then FreeGroup.of i else 1⟩

/-- The Dehn twist along a curve parallel to the outer boundary, which contains the base point. -/
def outerTwist (k : ℕ) : Monodromy (FreeGroup (Fin k)) (Fin k) :=
  ⟨MulAut.conj (outerLoop k), fun _ => outerLoop k⟩

/-- The product of the `p i`-th powers of the twists around the holes and of the `r`-th power of the outer twist. -/
def multiTwist {k : ℕ} (p : Fin k → ℤ) (r : ℤ) : Monodromy (FreeGroup (Fin k)) (Fin k) :=
  (List.ofFn fun i => holeTwist i ^ p i).prod * outerTwist k ^ r

/-- The standard presentation of the fundamental group of the Seifert fibered space over the sphere with the invariants
`(α i, β i)`: generators `q i` (which is `some i`) and the fiber `h` (which is `none`), where `h` is central,
`q i ^ α i * h ^ β i = 1`, and the product of all `q i` is `1`. (The space is Seifert fibered if all `α i` are nonzero.) -/
def seifertRelators {m : ℕ} (α β : Fin m → ℤ) : Set (FreeGroup (Option (Fin m))) :=
  {y | (∃ i : Fin m, y = ⁅FreeGroup.of (some i), FreeGroup.of none⁆) ∨
    (∃ i : Fin m, y = FreeGroup.of (some i) ^ α i * FreeGroup.of none ^ β i) ∨
    y = (List.ofFn fun i : Fin m => FreeGroup.of (some i)).prod}

/-! ### The torus with one hole -/

/-- The first standard generator. -/
abbrev x : FreeGroup (Fin 2) := FreeGroup.of 0

/-- The second standard generator. The loop `⁅x, y⁆` is parallel to the boundary. -/
abbrev y : FreeGroup (Fin 2) := FreeGroup.of 1

/-- The Dehn twist along `x`, with `x ↦ x` and `y ↦ y * x`. -/
def twistX : Monodromy (FreeGroup (Fin 2)) Empty where
  aut := MonoidHom.toMulEquiv (FreeGroup.lift ![x, y * x]) (FreeGroup.lift ![x, y * x⁻¹])
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
  arc := Empty.elim

/-- The Dehn twist along `y`, with `x ↦ x * y⁻¹` and `y ↦ y`. -/
def twistY : Monodromy (FreeGroup (Fin 2)) Empty where
  aut := MonoidHom.toMulEquiv (FreeGroup.lift ![x * y⁻¹, y]) (FreeGroup.lift ![x * y, y])
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
  arc := Empty.elim

/-- The integral Heisenberg group: the matrix with rows `(1, a, c)`, `(0, 1, b)`, `(0, 0, 1)`. -/
structure Heisenberg where
  a : ℤ
  b : ℤ
  c : ℤ

instance : Group Heisenberg where
  mul u v := ⟨u.a + v.a, u.b + v.b, u.c + v.c + u.a * v.b⟩
  one := ⟨0, 0, 0⟩
  inv u := ⟨-u.a, -u.b, -u.c + u.a * u.b⟩
  mul_assoc u v w := (Heisenberg.mk.injEq _ _ _ _ _ _).mpr ⟨(add_assoc _ _ _), (add_assoc _ _ _), by
    change u.c + v.c + u.a * v.b + w.c + (u.a + v.a) * w.b = u.c + (v.c + w.c + v.a * w.b) + u.a * (v.b + w.b)
    ring⟩
  one_mul u := (Heisenberg.mk.injEq _ _ _ _ _ _).mpr ⟨(zero_add _), (zero_add _), by
    change 0 + u.c + 0 * u.b = u.c
    ring⟩
  mul_one u := (Heisenberg.mk.injEq _ _ _ _ _ _).mpr ⟨(add_zero _), (add_zero _), by
    change u.c + 0 + u.a * 0 = u.c
    ring⟩
  inv_mul_cancel u := (Heisenberg.mk.injEq _ _ _ _ _ _).mpr ⟨(neg_add_cancel _), (neg_add_cancel _), by
    change -u.c + u.a * u.b + u.c + -u.a * u.b = 0
    ring⟩

open Monodromy in
theorem main :
    -- the annulus with the `n`-th power of the core twist: the group of the lens space `L(n, 1)`
    (∀ n : ℕ, Nonempty ((holeTwist (0 : Fin 1) ^ n).bookGroup ≃* Multiplicative (ZMod n))) ∧
    -- the disc with `k` holes and any product of boundary twists: the group of the Seifert fibered space over the sphere
    -- with the invariants `(p 0, 1), ..., (p (k - 1), 1), (r, 1)`
    (∀ (k : ℕ) (p : Fin k → ℤ) (r : ℤ),
      Nonempty ((multiTwist p r).bookGroup ≃* PresentedGroup (seifertRelators (Fin.snoc p r : Fin (k + 1) → ℤ) fun _ => 1))) ∧
    -- the twists of the torus with one hole fix the boundary loop, satisfy the braid relation, and the sixth power of the
    -- product is a twist along the boundary
    (twistX.aut ⁅x, y⁆ = ⁅x, y⁆ ∧ twistY.aut ⁅x, y⁆ = ⁅x, y⁆ ∧
      twistX * twistY * twistX = twistY * twistX * twistY ∧
      ((twistX * twistY) ^ 6).aut = MulAut.conj ⁅y, x⁆) ∧
    -- the torus with one hole and the `n`-th power of the product of the two twists
    Nonempty (((twistX * twistY) ^ 1).bookGroup ≃* Unit) ∧
    Nonempty (((twistX * twistY) ^ 2).bookGroup ≃* Multiplicative (ZMod 3)) ∧
    Nonempty (((twistX * twistY) ^ 3).bookGroup ≃* QuaternionGroup 2) ∧
    Nonempty (((twistX * twistY) ^ 4).bookGroup ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ∧
    Nonempty (((twistX * twistY) ^ 5).bookGroup ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) ∧
    Nonempty (((twistX * twistY) ^ 6).bookGroup ≃* Heisenberg) ∧
    ∀ n : ℕ, Finite ((twistX * twistY) ^ n).bookGroup ↔ 1 ≤ n ∧ n ≤ 5 := by
  sorry

end OMA.S_mo_397038
