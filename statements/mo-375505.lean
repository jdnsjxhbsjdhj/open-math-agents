import Mathlib

/-!
Source: https://mathoverflow.net/questions/375505
Credit: @Kay0k1

The bar construction of BG is the quotient by G of the Čech nerve of the free G-set G over a point.
What does one obtain when the Čech nerve is replaced by a hypercover, and does the resulting
simplicial object represent something new?

Let E be a simplicial set on which G acts simplicially, freely on vertices, and which is a
hypercover of the point through dimension two: it has a vertex, any two vertices bound an edge, and
any three matching edges bound a triangle. The hypercover analogue of BG is the simplicial set
E / G. For every coefficient group A, holonomy at a base vertex identifies
  one-cocycles on E / G with values in A, modulo coboundaries,
with
  homomorphisms from G to A, modulo conjugation.
This does not depend on E: every hypercover version represents the same functor as BG.
-/

namespace OMA.S_mo_375505

open CategoryTheory Simplicial

/-- A one-cocycle on the quotient simplicial set E / G. -/
def Cocycle (G A : Type) [Group G] [Group A] (E : SSet.{0})
    [∀ n, MulAction G (E.obj n)] (c : MulAction.orbitRel.Quotient G (E _⦋1⦌) → A) : Prop :=
  ∀ t : E _⦋2⦌, c (Quotient.mk _ (E.δ 1 t)) =
    c (Quotient.mk _ (E.δ 2 t)) * c (Quotient.mk _ (E.δ 0 t))

/-- Two cochains on E / G which differ by a gauge transformation on vertices of E / G. -/
def Cohomologous (G A : Type) [Group G] [Group A] (E : SSet.{0})
    [∀ n, MulAction G (E.obj n)] (c c' : MulAction.orbitRel.Quotient G (E _⦋1⦌) → A) : Prop :=
  ∃ h : MulAction.orbitRel.Quotient G (E _⦋0⦌) → A, ∀ e : E _⦋1⦌,
    c' (Quotient.mk _ e) =
      (h (Quotient.mk _ (E.δ 1 e)))⁻¹ * c (Quotient.mk _ e) * h (Quotient.mk _ (E.δ 0 e))

theorem main :
    ∀ (G A : Type) [Group G] [Group A] (E : SSet.{0}) [∀ n, MulAction G (E.obj n)],
      (∀ {m n} (f : m ⟶ n) (g : G) (x : E.obj m), E.map f (g • x) = g • E.map f x) →
      (∀ (g : G) (x : E _⦋0⦌), g • x = x → g = 1) →
      (∀ x y : E _⦋0⦌, ∃ e : E _⦋1⦌, E.δ 1 e = x ∧ E.δ 0 e = y) →
      (∀ p q r : E _⦋1⦌, E.δ 1 p = E.δ 1 r → E.δ 0 p = E.δ 1 q → E.δ 0 q = E.δ 0 r →
        ∃ t : E _⦋2⦌, E.δ 2 t = p ∧ E.δ 0 t = q ∧ E.δ 1 t = r) →
      ∀ x₀ : E _⦋0⦌, ∃ hol : {c // Cocycle G A E c} → (G →* A),
        (∀ c g e, E.δ 1 e = x₀ → E.δ 0 e = g • x₀ → hol c g = c.1 (Quotient.mk _ e)) ∧
        Function.Surjective hol ∧
        (∀ c c', Cohomologous G A E c.1 c'.1 ↔ ∃ a : A, ∀ g, hol c' g = a⁻¹ * hol c g * a) := by
  sorry

end OMA.S_mo_375505
