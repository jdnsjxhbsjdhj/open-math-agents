import Mathlib

namespace OMA.S_mo_203457

/-- Coordinates of d H − ∑ mᵢ Eᵢ in the intersection lattice of the n-fold blowup of ℂP². -/
abbrev DivClass (n : ℕ) := ℤ × (Fin n → ℤ)

def intersection {n : ℕ} (x y : DivClass n) : ℤ :=
  x.1 * y.1 - ∑ i, x.2 i * y.2 i

/-- The class d H − m ∑_{i ∈ S} Eᵢ. -/
def uniformClass {n : ℕ} (d m : ℤ) (S : Finset (Fin n)) : DivClass n :=
  (d, fun i => if i ∈ S then m else 0)

/-- The genus-one adjunction equation x² = (−K)·x = q, with positive degree
and nonnegative intersections against all numerical exceptional classes of
nonnegative degree. These are lattice conditions only. -/
def torusData {n : ℕ} (x : DivClass n) (q : ℤ) : Prop :=
  0 < x.1 ∧ intersection x x = q ∧
  intersection x (uniformClass 3 1 Finset.univ) = q ∧
  ∀ e : DivClass n, 0 ≤ e.1 → intersection e e = -1 →
    intersection e (uniformClass 3 1 Finset.univ) = 1 → 0 ≤ intersection x e

/-- Reflection in the square −2 root H − Eᵢ − Eⱼ − Eₖ. -/
def cremonaStep {n : ℕ} (x y : DivClass n) : Prop :=
  ∃ S : Finset (Fin n), S.card = 3 ∧
    y = x + intersection x (uniformClass 1 1 S) • uniformClass 1 1 S

/-- Classification of positive-square numerical torus classes in the rational
blowup lattice. At square +1 only the cubic through eight points occurs up to
Cremona transformations, and at least eight blowups are necessary. -/
theorem main : ∀ (n : ℕ) (q : ℤ), 0 < q →
    ((∃ x : DivClass n, torusData x q) ↔ q ≤ 9 ∧ 9 - q ≤ (n : ℤ)) ∧
    (∀ x : DivClass n, torusData x q ↔
      (∃ S : Finset (Fin n), (S.card : ℤ) = 9 - q ∧
        Relation.ReflTransGen cremonaStep (uniformClass 3 1 S) x) ∨
      (q = 8 ∧ ∃ S : Finset (Fin n), S.card = 2 ∧
        Relation.ReflTransGen cremonaStep (uniformClass 4 2 S) x)) := by sorry

end OMA.S_mo_203457
