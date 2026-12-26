import Mathlib

/-! MathOverflow 143604: when does a levelwise fibration realize to a fibration.
Scope: Moore theorem in relative form. A levelwise surjective homomorphism of simplicial groups
has the horn filling property (it is a Kan fibration), in every dimension. This is the group valued
case of the Kan condition on the map. Geometric realization, the Pi infinity condition of Anderson
and the case of general simplicial spaces are not formalized. -/

namespace OMA.S_mo_143604

open CategoryTheory

theorem main : ∀ (G H : SimplicialObject GrpCat.{0}) (f : G ⟶ H),
    (∀ n, Function.Surjective (f.app n)) →
    (∀ (k i : Fin 2), i ≠ k → ∀ (x : G.obj (Opposite.op (SimplexCategory.mk 0)))
      (b : H.obj (Opposite.op (SimplexCategory.mk 1))), f.app _ x = H.δ i b →
      ∃ y : G.obj (Opposite.op (SimplexCategory.mk 1)), f.app _ y = b ∧ G.δ i y = x) ∧
    (∀ (m : ℕ) (k : Fin (m + 3))
      (x : Fin (m + 3) → G.obj (Opposite.op (SimplexCategory.mk (m + 1))))
      (b : H.obj (Opposite.op (SimplexCategory.mk (m + 2)))),
      (∀ i, i ≠ k → f.app _ (x i) = H.δ i b) →
      (∀ i j : Fin (m + 2), i ≤ j → i.castSucc ≠ k → j.succ ≠ k →
        G.δ i (x j.succ) = G.δ j (x i.castSucc)) →
      ∃ y : G.obj (Opposite.op (SimplexCategory.mk (m + 2))),
        f.app _ y = b ∧ ∀ i, i ≠ k → G.δ i y = x i) := by
  sorry

end OMA.S_mo_143604
