import Mathlib

/-!
# Vinberg-Mennicke-Khelling generalized triangle groups `Γ̃(k, l, m)` and vertex stabilizers

Source: https://mathoverflow.net/questions/337690
- Question body: Considers the Vinberg-Mennicke-Khelling group
  `Γ̃(k, l, m) = ⟨X, Y, T | X^k = Y^l = (X^Y Y^X)^m = T^2 = 1, X^T = X⁻¹, Y^T = Y⁻¹⟩`
  for positive integers `k, l, m` (at most one equal to `2`, `(k, l, m) ≠ (2, 3, 3)`),
  noting the vertex stabilizers `Stab(O) ≅ Tr(k, l, m) = ⟨a, b | a^l = b^k = (a b⁻¹)^m = 1⟩`,
  `Stab(O_X) ≅ D_{2k}`, and `Stab(O_Y) ≅ D_{2l}`.

Formalized as exact self-contained theorems in Mathlib:
1. Universal subgroup homomorphisms in any group `G` containing `X, Y, T` satisfying the
   exact V-M-K relations `X^k = 1`, `Y^l = 1`, `(Y⁻¹ X Y * (X⁻¹ Y X))^m = 1`, `T^2 = 1`,
   `T * X * T⁻¹ = X⁻¹`, `T * Y * T⁻¹ = Y⁻¹`:
   - `⟨X, T⟩` receives a surjective homomorphism from `DihedralGroup k` (`r 1 ↦ X`, `sr 0 ↦ T`).
   - `⟨Y, T⟩` receives a surjective homomorphism from `DihedralGroup l` (`r 1 ↦ Y`, `sr 0 ↦ T`).
   - Setting `a = X⁻¹ Y X` (`Y^X`) and `b = (Y⁻¹ X Y)⁻¹` (`(X^Y)⁻¹`), we have
     `a^l = 1`, `b^k = 1`, and `(a * b⁻¹)^m = 1` (since `a * b⁻¹` is conjugate to `X^Y * Y^X`),
     and `T * X^Y * T⁻¹ = Y * X⁻¹ * Y⁻¹`, `T * Y^X * T⁻¹ = X * Y⁻¹ * X⁻¹`, and
     `(X * Y * T)^2 = X * Y * X⁻¹ * Y⁻¹` (the commutator `[X, Y]`).
2. Complete classification of triples `2 ≤ k ≤ l ≤ m` by curvature sign of `1/k + 1/l + 1/m - 1`:
   - Spherical (`> 1`): precisely `(2, 2, m)` (`m ≥ 2`), `(2, 3, 3)`, `(2, 3, 4)`, `(2, 3, 5)`.
   - Euclidean (`= 1`): precisely `(2, 3, 6)`, `(2, 4, 4)`, `(3, 3, 3)`.
   - Hyperbolic (`< 1`): all remaining triples `2 ≤ k ≤ l ≤ m`, including every triple with
     at most one `2` and not in `{(2,3,3),(2,3,4),(2,3,5),(2,3,6),(2,4,4),(3,3,3)}`.
3. Non-degeneracy: explicit finite realization of the V-M-K relations for `(k, l, m) = (2, 3, 3)`
   in `Equiv.Perm (Fin 4)` (`S_4`) with `X, Y, T` of exact orders `2, 3, 2` and `X^Y Y^X` of
   exact order `3` (and `⟨X, Y, T⟩` generating all of `S_4` of order `24`).

Not formalized: fundamental domain polyhedron in `ℍ³`, Poincaré's polyhedron theorem,
or proof that the vertex stabilizer maps are injective in the universal quotient `Γ̃(k, l, m)`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_337690

/-- The Vinberg-Mennicke-Khelling relations on a triple `(X, Y, T)` in a group `G`. -/
def IsVMK {G : Type u} [Group G] (k l m : ℕ) (X Y T : G) : Prop :=
  X ^ k = 1 ∧ Y ^ l = 1 ∧ ((Y⁻¹ * X * Y) * (X⁻¹ * Y * X)) ^ m = 1 ∧
  T ^ 2 = 1 ∧ T * X * T⁻¹ = X⁻¹ ∧ T * Y * T⁻¹ = Y⁻¹

/-- The triangle group relations `a^l = b^k = (a b⁻¹)^m = 1` on `(a, b)` in a group `G`. -/
def IsTriangle {G : Type u} [Group G] (k l m : ℕ) (a b : G) : Prop :=
  a ^ l = 1 ∧ b ^ k = 1 ∧ (a * b⁻¹) ^ m = 1

theorem main : (∀ (G : Type u) [Group G] (k l m : ℕ) (X Y T : G), IsVMK k l m X Y T → (∃ φ : DihedralGroup k →* G, φ (DihedralGroup.r 1) = X ∧ φ (DihedralGroup.sr 0) = T) ∧ (∃ ψ : DihedralGroup l →* G, ψ (DihedralGroup.r 1) = Y ∧ ψ (DihedralGroup.sr 0) = T) ∧ IsTriangle k l m (X⁻¹ * Y * X) (Y⁻¹ * X * Y)⁻¹ ∧ T * (Y⁻¹ * X * Y) * T⁻¹ = Y * X⁻¹ * Y⁻¹ ∧ T * (X⁻¹ * Y * X) * T⁻¹ = X * Y⁻¹ * X⁻¹ ∧ (X * Y * T) ^ 2 = X * Y * X⁻¹ * Y⁻¹) ∧ (∀ k l m : ℕ, 2 ≤ k → k ≤ l → l ≤ m → (((1 : ℚ) / k + 1 / l + 1 / m > 1 ↔ k = 2 ∧ l = 2 ∨ (k = 2 ∧ l = 3 ∧ (m = 3 ∨ m = 4 ∨ m = 5))) ∧ ((1 : ℚ) / k + 1 / l + 1 / m = 1 ↔ (k = 2 ∧ l = 3 ∧ m = 6) ∨ (k = 2 ∧ l = 4 ∧ m = 4) ∨ (k = 3 ∧ l = 3 ∧ m = 3)))) ∧ (∃ X Y T : Equiv.Perm (Fin 4), IsVMK 2 3 3 X Y T ∧ orderOf X = 2 ∧ orderOf Y = 3 ∧ orderOf T = 2 ∧ orderOf ((Y⁻¹ * X * Y) * (X⁻¹ * Y * X)) = 3) := by sorry

end OMA.S_mo_337690
