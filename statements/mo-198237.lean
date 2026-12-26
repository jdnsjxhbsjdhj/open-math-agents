import Mathlib

/- Numerical core of adjunction for an ample but not necessarily very ample D. N is the numerical lattice with intersection form B, L = K + D has positive square, and the Hodge index theorem is a hypothesis. An irreducible curve is recorded by its class C, arithmetic genus g, adjunction and D.C > 0. It has L.C = 0 exactly when it is a (-1)-curve with D.C = 1, and two such curves are disjoint. Birationality and base point freeness of L are not claimed. -/
namespace OMA.S_mo_198237


theorem main : ∀ (N : Type) [AddCommGroup N] (B : N →+ N →+ ℤ) (K D : N),
    (∀ x y, B x y = B y x) →
    0 < B (K + D) (K + D) →
    (∀ x, B (K + D) x = 0 → x ≠ 0 → B x x < 0) →
    (∀ (C : N) (g : ℕ), B C C + B K C = 2 * (g : ℤ) - 2 → 0 < B D C →
      (B (K + D) C = 0 ↔ g = 0 ∧ B C C = -1 ∧ B D C = 1)) ∧
    (∀ C E : N, C ≠ E → 0 ≤ B C E →
      B C C = -1 → B D C = 1 → B (K + D) C = 0 →
      B E E = -1 → B D E = 1 → B (K + D) E = 0 → B C E = 0) := by
  sorry

end OMA.S_mo_198237
