import Mathlib

/-!
# When can the half Tate twist be removed from the Satake dual group?

Source: https://mathoverflow.net/questions/506233

Without a chosen square root of the Tate twist, the geometric Satake dual group is the modified group
G1 = (G × Gm) / <(z, -1)>, where G is the usual dual group and z = 2ρ(-1) is a central element of
order at most two. Removing the choice means identifying G1 with G × Gm compatibly with the
inclusion of G and with the weight map (g, t) ↦ t^2.

The statement: such an identification exists exactly when z is the value at -1 of a central
cocharacter. For G = SL2 and z = -1 (the dual side of PGL2) there is none, so no identification
restricting to the identity on G exists; for z = 1 one is given by the trivial cocharacter.
-/

namespace OMA.S_mo_506233

theorem main :
    (∀ (G T G1 : Type) [Group G] [CommGroup T] [Group G1] (z : G) (ε : T),
      z ∈ Subgroup.center G → z ^ 2 = 1 → ε ^ 2 = 1 → ε ≠ 1 →
      ∀ (π : G × T →* G1), Function.Surjective π → π.ker = Subgroup.zpowers (z, ε) →
      ∀ sq : T →* T, Function.Surjective sq → (∀ t, sq t = 1 ↔ t = 1 ∨ t = ε) →
        ((∃ φ : G1 ≃* G × T, (∀ g, φ (π (g, 1)) = (g, 1)) ∧ ∀ g t, (φ (π (g, t))).2 = sq t) ↔
          ∃ lam : T →* G, (∀ t, lam t ∈ Subgroup.center G) ∧ lam ε = z)) ∧
    (∀ (k : Type) [Field k] [IsAlgClosed k], (2 : k) ≠ 0 →
      ∀ (G1 : Type) [Group G1] (π : Matrix.SpecialLinearGroup (Fin 2) k × kˣ →* G1),
        Function.Surjective π → π.ker = Subgroup.zpowers (-1, -1) →
        ¬ ∃ φ : G1 ≃* Matrix.SpecialLinearGroup (Fin 2) k × kˣ, ∀ g, φ (π (g, 1)) = (g, 1)) := by
  sorry

end OMA.S_mo_506233
