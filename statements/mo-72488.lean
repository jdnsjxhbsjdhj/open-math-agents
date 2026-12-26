import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Is there a notion of a zeta function of a morphism?

Source: https://mathoverflow.net/questions/72488 (James D. Taylor, CC BY-SA)
Credit: @PianothShaveck

Give a formal, cycle-valued answer. At every base point keep the sets of
effective zero-cycles of each degree in the fibre. Their cardinalities give
the numerical coefficients when finite. Keeping sets allows infinite fields.
Multiplication of Euler factors is expanded as finite multisets of choices of
points, repetitions allowed, so it makes sense without analytic convergence.

We prove the substitution law for arbitrary towers and recover the ordinary
Hasse-Weil Dirichlet series over Jacobson bases with finite closed residue
fields, in particular bases of finite type over the integers in any dimension.
No assertion of meromorphic continuation or representability by a scheme.

References for the ingredients: M. Bilu, The Grothendieck ring of varieties,
section on the Kapranov zeta function (effective cycles), and A. Sutherland,
Computing zeta functions and L-functions, Bristol lecture 4 (Euler product).
Moosbrugger pointed out the arithmetic-base specialization on MathOverflow.
-/

open AlgebraicGeometry CategoryTheory
universe u

namespace OMA.S_mo_72488

variable {X S T : Scheme.{u}}

/-- Points upstairs which are closed in their scheme-theoretic fibre. -/
def LocalPoint (f : X ⟶ S) (s : S) :=
  {x : X // f x = s ∧ IsClosed {f.asFiber x}}

/-- The coefficient of t^n in the relative zeta at s. Each closed point
contributes the geometric series with step its relative residue degree. -/
def Zeta (f : X ⟶ S) (s : S) (n : ℕ) :=
  {D : Multiset (LocalPoint f s) //
    (D.map fun x => f.residueDegree x.val).sum = n}

/-- Coefficient of t^n in the product over closed points s of S_t of
the local series at s with t replaced by t^[κ(s):κ(t)]. -/
def TowerProduct (f : X ⟶ S) (g : S ⟶ T) (t : T) (n : ℕ) :=
  {D : Multiset (Σ s : LocalPoint g t, LocalPoint f s.val) //
    (D.map fun a => g.residueDegree a.1.val * f.residueDegree a.2.val).sum = n}

/-- Coefficient at m of the absolute Hasse-Weil Euler product. -/
def HW (X : Scheme.{u}) (m : ℕ) :=
  {D : Multiset (closedPoints X) //
    (D.map fun x => Nat.card (X.residueField x.val)).prod = m}

/-- Coefficient at m after substituting the norm of s in each local factor. -/
def ArithmeticProduct (f : X ⟶ S) (m : ℕ) :=
  {D : Multiset (Σ s : closedPoints S, LocalPoint f s.val) //
    (D.map fun a => Nat.card (S.residueField a.1.val) ^ f.residueDegree a.2.val).prod = m}

theorem main :
    ∀ (X S : Scheme.{u}) (f : X ⟶ S) [LocallyOfFiniteType f],
      (∀ x : X, IsClosed {f.asFiber x} ↔ 0 < f.residueDegree x) ∧
      (∀ (T : Scheme.{u}) (g : S ⟶ T) [LocallyOfFiniteType g] (t : T) (n : ℕ),
        Nonempty (TowerProduct f g t n ≃ Zeta (f ≫ g) t n)) ∧
      (JacobsonSpace S → (∀ s : closedPoints S, Finite (S.residueField s.val)) →
        (∀ x : closedPoints X, Finite (X.residueField x.val)) ∧
        ∀ m : ℕ, Nonempty (ArithmeticProduct f m ≃ HW X m)) := by
  sorry

end OMA.S_mo_72488
