import Mathlib

/-!
# A normal projective rational surface with non-trivial Brauer group: the cubic x y z = w^3

The minimal resolution is the plane blown up in six points, with Picard lattice Z^7 and the
intersection form diag(1,-1,...,-1).  The exceptional curves form three chains of type A_2.

Source: https://mathoverflow.net/questions/219156
Credit: @Kay0k1
-/

namespace OMA.S_mo_219156

theorem main :
    (∀ x y z w : ℂ, (y * z = 0 ∧ x * z = 0 ∧ x * y = 0 ∧ 3 * w ^ 2 = 0) →
      x * y * z = w ^ 3 → w = 0 ∧ ((y = 0 ∧ z = 0) ∨ (x = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 0))) ∧
    (∀ s t : ℂ, (s ^ 2 * t) * (s * t ^ 2) * 1 = (s * t) ^ 3) ∧
    (∀ x y w : ℂ, x * y * 1 = w ^ 3 → w ≠ 0 →
      ∃! p : ℂ × ℂ, x = p.1 ^ 2 * p.2 ∧ y = p.1 * p.2 ^ 2 ∧ w = p.1 * p.2) ∧
    let B : (Fin 7 → ℤ) → (Fin 7 → ℤ) → ℤ := fun u v =>
      u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3 - u 4 * v 4 - u 5 * v 5 - u 6 * v 6
    let C : Fin 6 → (Fin 7 → ℤ) := ![
      ![0, 1, -1, 0, 0, 0, 0], ![0, 0, 1, -1, 0, 0, 0],
      ![0, 0, 0, 0, 1, -1, 0], ![0, 0, 0, 0, 0, 1, -1],
      ![1, -1, -1, -1, 0, 0, 0], ![1, 0, 0, 0, -1, -1, -1]]
    (∀ i j : Fin 6, B (C i) (C j) =
      if i = j then -2 else if i.val / 2 = j.val / 2 then 1 else 0) ∧
    (∀ i : Fin 6, B ![-3, 1, 1, 1, 1, 1, 1] (C i) = 0) ∧
    ∃ (r : (Fin 7 → ℤ) →+ (Fin 6 → ℤ)) (chi : (Fin 6 → ℤ) →+ ZMod 3),
      (∀ D i, r D i = B D (C i)) ∧
      Function.Surjective chi ∧
      (∀ phi : Fin 6 → ℤ, chi phi = 0 ↔ ∃ D, r D = phi) ∧
      Nonempty (((Fin 6 → ℤ) ⧸ r.range) ≃+ ZMod 3) ∧
      ∃ D : Fin 7 → ℤ,
        D ∉ AddSubgroup.closure (Set.range C) ∧ 3 • D ∈ AddSubgroup.closure (Set.range C) := by
  sorry

end OMA.S_mo_219156
