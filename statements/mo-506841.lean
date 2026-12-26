import Mathlib

/- Cremona involutions of projective three space preserving a nodal quartic such as a Kummer surface. Write the quartic with node p = [0:0:0:1] as F = a(x) w^2 + 2 b(x) w + c(x) with a, b, c homogeneous of degrees 2, 3, 4. The cubic map (x, w) to (a x, -(a w + 2 b)) (the deck involution of projection from the node) satisfies F o phi = a^4 F and phi o phi = a^4 id. Its indeterminacy is the node together with the lines over points of a = b = 0 (six lines in the Kummer case), and such a line meets the surface away from the node only if c vanishes there, in which case it lies on the surface. So when c is nonzero on the six directions the indeterminacy meets the surface only at the node. The classification of the whole group is not addressed. -/
namespace OMA.S_mo_506841

def F {k : Type} [Field k] (a b c : (Fin 3 → k) → k) (x : Fin 3 → k) (w : k) : k :=
  a x * w ^ 2 + 2 * b x * w + c x

def phi {k : Type} [Field k] (a b : (Fin 3 → k) → k) (q : (Fin 3 → k) × k) : (Fin 3 → k) × k :=
  (a q.1 • q.1, -(a q.1 * q.2 + 2 * b q.1))

theorem main : ∀ (k : Type) [Field k] (a b c : (Fin 3 → k) → k),
    (∀ t x, a (t • x) = t ^ 2 * a x) → (∀ t x, b (t • x) = t ^ 3 * b x) →
    (∀ t x, c (t • x) = t ^ 4 * c x) → (2 : k) ≠ 0 →
    (∀ x w, F a b c (phi a b (x, w)).1 (phi a b (x, w)).2 = a x ^ 4 * F a b c x w) ∧
    (∀ x w, phi a b (phi a b (x, w)) = (a x ^ 4 • x, a x ^ 4 * w)) ∧
    (∀ x w, phi a b (x, w) = 0 ↔ x = 0 ∨ (a x = 0 ∧ b x = 0)) ∧
    (∀ x w, x ≠ 0 → phi a b (x, w) = 0 → F a b c x w = 0 → c x = 0 ∧ ∀ w', F a b c x w' = 0) ∧
    ((∀ x, x ≠ 0 → a x = 0 → b x = 0 → c x ≠ 0) →
      ∀ x w, phi a b (x, w) = 0 → F a b c x w = 0 → x = 0) := by
  sorry

end OMA.S_mo_506841
