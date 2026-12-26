import Mathlib

/-!
Source: https://mathoverflow.net/questions/333123
Credit: @Kay0k1

Diagram chase behind independence of the image of K'(model) -> K(generic fibre): for two models A1, A2 dominated by a third A3 with push-forwards p_i compatible with restriction to the generic fibre (j_i o p_i = j_3), the image from A3 lies in both images; if moreover each p_i has a section s_i (a pull-back with p_i o s_i = id, which is what regularity supplies via the projection formula), all three images coincide. Scope: abstract linear algebra of the argument; K-theory, the existence of pull-backs and the projection formula are hypotheses, not formalized.
-/

namespace OMA.S_mo_333123

theorem main :
  ∀ (R A1 A2 A3 B : Type) [CommRing R] [AddCommGroup A1] [AddCommGroup A2] [AddCommGroup A3]
    [AddCommGroup B] [Module R A1] [Module R A2] [Module R A3] [Module R B]
    (j1 : A1 →ₗ[R] B) (j2 : A2 →ₗ[R] B) (j3 : A3 →ₗ[R] B)
    (p1 : A3 →ₗ[R] A1) (p2 : A3 →ₗ[R] A2),
    j1 ∘ₗ p1 = j3 → j2 ∘ₗ p2 = j3 →
    (LinearMap.range j3 ≤ LinearMap.range j1 ⊓ LinearMap.range j2) ∧
    (∀ (s1 : A1 →ₗ[R] A3) (s2 : A2 →ₗ[R] A3),
      p1 ∘ₗ s1 = LinearMap.id → p2 ∘ₗ s2 = LinearMap.id →
      LinearMap.range j1 = LinearMap.range j3 ∧ LinearMap.range j2 = LinearMap.range j3) := by
  sorry

end OMA.S_mo_333123
