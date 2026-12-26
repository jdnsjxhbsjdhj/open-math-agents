import Mathlib

/-!
# Commutation of lifts under complex conjugation (group theoretic core)

Source: https://mathoverflow.net/questions/229398

Write E = Gal(L_0'/F''), A = Gal(L_0'/H_infinity), so E/A = Gal(H_infinity/F'') is abelian and A is
central in E (the T_i act trivially on A). Complex conjugation induces an automorphism J of E which,
by assumption, inverts E/A. The first part of main shows: if J also acts on A by inversion (the minus
part) and A has no 2-torsion (p odd), then E is abelian, so any two lifts t_1, t_2 commute.
The second part shows the sign on A is essential: there is a group of order 27 satisfying all the
other hypotheses, with J trivial on A, in which two lifts do not commute.
-/

namespace OMA.S_mo_229398

theorem main :
    (∀ (E : Type) [Group E] (A : Subgroup E) (J : E ≃* E),
        (∀ a ∈ A, ∀ g : E, a * g = g * a) →
        (∀ x y : E, x * y * x⁻¹ * y⁻¹ ∈ A) →
        (∀ x : E, J x * x ∈ A) →
        (∀ a ∈ A, J a = a⁻¹) →
        (∀ a ∈ A, a * a = 1 → a = 1) →
        ∀ x y : E, x * y = y * x) ∧
    (∃ (E : Type) (_ : Group E) (A : Subgroup E) (J : E ≃* E),
        Nat.card E = 27 ∧
        (∀ a ∈ A, ∀ g : E, a * g = g * a) ∧
        (∀ x y : E, x * y * x⁻¹ * y⁻¹ ∈ A) ∧
        (∀ x : E, J x * x ∈ A) ∧
        (∀ a ∈ A, J a = a) ∧
        (∀ a ∈ A, a * a = 1 → a = 1) ∧
        ∃ x y : E, x * y ≠ y * x) := by
  sorry

end OMA.S_mo_229398
