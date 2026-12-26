import Mathlib

/-!
Source: https://mathoverflow.net/questions/385131
Credit: @Kay0k1

The Lang mechanism behind representations of G(F_q) as a trace of Frobenius. If the Lang map is surjective then the
Frobenius twisted conjugation groupoid of G has one isomorphism class, so functors out of it into any category are
representations of the fixed point group. Lang surjectivity is checked for the additive and multiplicative groups.
Scope: groupoid level on points only. No sheaf theory, no derived categories, no 2-categorical trace.
-/

open CategoryTheory

namespace OMA.S_mo_385131

theorem main :
  (∀ (G : Type) [Group G] (F : G →* G),
    ∃ A : MulAction G G, (∀ g x : G, A.smul g x = g * x * (F g)⁻¹) ∧
      ((∀ x : G, ∃ g : G, A.smul g 1 = x) ↔ Function.Surjective (fun g : G => g⁻¹ * F g)) ∧
      (Function.Surjective (fun g : G => g⁻¹ * F g) →
        ∀ (C : Type 1) [Category.{0} C],
          Nonempty ((@ActionCategory G _ G A ⥤ C) ≌ (SingleObj (F.eqLocus (MonoidHom.id G)) ⥤ C)))) ∧
  (∀ (K : Type) [Field K] [IsAlgClosed K] (q : ℕ), 1 < q →
    (∀ a : K, ∃ t : K, t ^ q - t = a) ∧ (∀ a : K, a ≠ 0 → ∃ t : K, t ≠ 0 ∧ t⁻¹ * t ^ q = a)) := by
  sorry

end OMA.S_mo_385131
