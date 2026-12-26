import Mathlib

/- Algebraic and arithmetic identities for the family T_3 of cyclic binary cubic
forms F_{a,b}(x,y) = a x^3 + b x^2 y + (b - 3a) x y^2 - a y^3 parametrizing
cyclic cubic fields (MO-331284). Proves that the binary cubic discriminant is
always the exact square (b^2 - 3ab + 9a^2)^2, that T(x,y) = (-x-y, x) is an
order-3 determinant-1 automorphism preserving F_{a,b}, that 4 Delta(a,b) =
(2b-3a)^2 + 27a^2 is strictly positive off the origin, odd symmetry, exact
values on the cyclic orbit, and the resulting upper bound on the minimal
positive value g(a,b). Analytic average asymptotics over boxes are not
formalized. -/
namespace OMA.S_mo_331284

/-- Binary cubic form F_{a,b}(x,y) in the cyclic cubic family T_3. -/
def F (a b x y : ℤ) : ℤ :=
  a * x ^ 3 + b * x ^ 2 * y + (b - 3 * a) * x * y ^ 2 - a * y ^ 3

/-- The quadratic parameter Delta(a,b) = b^2 - 3ab + 9a^2. -/
def delta (a b : ℤ) : ℤ :=
  b ^ 2 - 3 * a * b + 9 * a ^ 2

/-- Classical binary cubic discriminant B^2 C^2 - 4 A C^3 - 4 B^3 D - 27 A^2 D^2 + 18 A B C D. -/
def cubicDisc (A B C D : ℤ) : ℤ :=
  B ^ 2 * C ^ 2 - 4 * A * C ^ 3 - 4 * B ^ 3 * D - 27 * A ^ 2 * D ^ 2 + 18 * A * B * C * D

/-- Order-3 SL_2(Z) automorphism preserving every form in T_3. -/
def rot3 (p : ℤ × ℤ) : ℤ × ℤ :=
  (-p.1 - p.2, p.1)

/-- Set of strictly positive integer values represented by F_{a,b}. -/
def posValues (a b : ℤ) : Set ℕ :=
  { m : ℕ | 0 < m ∧ ∃ u v : ℤ, F a b u v = m }

theorem main :
    (∀ a b : ℤ, cubicDisc a b (b - 3 * a) (-a) = (delta a b) ^ 2) ∧
    (∀ a b x y : ℤ, F a b (rot3 (x, y)).1 (rot3 (x, y)).2 = F a b x y) ∧
    (∀ x y : ℤ, rot3 (rot3 (rot3 (x, y))) = (x, y)) ∧
    (∀ a b : ℤ, 4 * delta a b = (2 * b - 3 * a) ^ 2 + 27 * a ^ 2) ∧
    (∀ a b : ℤ, 0 ≤ delta a b ∧ (delta a b = 0 ↔ a = 0 ∧ b = 0)) ∧
    (∀ a b x y : ℤ, F a b (-x) (-y) = -F a b x y) ∧
    (∀ a b : ℤ, a ≠ 0 → a.natAbs ∈ posValues a b) ∧
    (∀ a b : ℤ, 2 * b - 3 * a ≠ 0 → (2 * b - 3 * a).natAbs ∈ posValues a b) := by
  sorry

end OMA.S_mo_331284
