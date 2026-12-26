import Mathlib

namespace OMA.S_mo_344133

/-!
# Amalgamated free product pushout uniqueness, trivial splitting, and Mayer-Vietoris Euler splitting

Source: https://mathoverflow.net/q/344133 (question body recalls Cappell's splitting theorem:
if a closed connected manifold Y of dimension > 4 has fundamental group pi_1(Y) = G_1 *_H G_2,
then Y splits along a codimension-1 submanifold X with pi_1(X) = H and pi_1(Y_j) = G_j).

Formalized here are the exact algebraic and topological invariants of amalgamated splittings:
(1) exact uniqueness of the pushout / amalgamated free product G_1 *_H G_2 up to unique group
    isomorphism: any two pushout cones (P, i_1, i_2) and (Q, j_1, j_2) over H -> G_1, H -> G_2
    are canonically isomorphic via a unique group isomorphism e : P ~= Q intertwining the inclusions;
(2) exact trivial splitting when H ~= G_1: if f_1 : H ->* G_1 is an isomorphism, then G_2 with
    inclusions f_2 o f_1^{-1} and id is a pushout cone for G_1 <- H -> G_2;
(3) exact non-abelian free-group witness F_2 = Z * Z: the two generators a = of 0, b = of 1 are
    nontrivial and do not commute (a * b != b * a), while the abelianization map F_2 -> Z x Z is
    surjective;
(4) exact Mayer-Vietoris Euler-characteristic splitting chi(Y) = chi(Y_1) + chi(Y_2) - chi(X)
    (so in odd dimensions where chi(Y) = 0, chi(Y_1) + chi(Y_2) = chi(X)).

Not formalized: high-dimensional surgery-theoretic splitting of closed manifolds along
codimension-1 submanifolds (Cappell's theorem).

Credit: @yhay81
-/

def IsAmalgPushout {H G1 G2 P : Type} [Group H] [Group G1] [Group G2] [Group P]
    (f1 : H →* G1) (f2 : H →* G2) (i1 : G1 →* P) (i2 : G2 →* P) : Prop :=
  i1.comp f1 = i2.comp f2 ∧
  ∀ (T : Type) [Group T] (g1 : G1 →* T) (g2 : G2 →* T),
    g1.comp f1 = g2.comp f2 → ∃! u : P →* T, u.comp i1 = g1 ∧ u.comp i2 = g2

theorem main : (∀ (H G1 G2 P Q : Type) [Group H] [Group G1] [Group G2] [Group P] [Group Q] (f1 : H →* G1) (f2 : H →* G2) (i1 : G1 →* P) (i2 : G2 →* P) (j1 : G1 →* Q) (j2 : G2 →* Q), IsAmalgPushout f1 f2 i1 i2 → IsAmalgPushout f1 f2 j1 j2 → ∃ e : P ≃* Q, e.toMonoidHom.comp i1 = j1 ∧ e.toMonoidHom.comp i2 = j2) ∧ (∀ (H G1 G2 : Type) [Group H] [Group G1] [Group G2] (f1 : H ≃* G1) (f2 : H →* G2), IsAmalgPushout f1.toMonoidHom f2 (f2.comp f1.symm.toMonoidHom) (MonoidHom.id G2)) ∧ (let a : FreeGroup (Fin 2) := FreeGroup.of 0; let b : FreeGroup (Fin 2) := FreeGroup.of 1; a ≠ 1 ∧ b ≠ 1 ∧ a * b ≠ b * a ∧ Function.Surjective (FreeGroup.lift (fun i : Fin 2 => if i = 0 then (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) else ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ))))) ∧ (∀ (χY χY1 χY2 χX : ℤ), χY = χY1 + χY2 - χX → (χY = 0 → χY1 + χY2 = χX)) := by sorry

end OMA.S_mo_344133
