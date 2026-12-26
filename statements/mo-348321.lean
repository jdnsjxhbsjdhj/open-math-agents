import Mathlib

/-!
# Abel–Jacobi Torsion Subgroups and Weight-3 Hodge Symmetry

Source: https://mathoverflow.net/questions/348321 (question body asking whether
the image of the Abel–Jacobi map `𝒵²(X)_hom → J³(X)` is torsion when `h^{2,1}(X) = 0`).

1. For any additive abelian group `A`, the torsion subset
   `T := {a : A | ∃ n : ℕ, 1 ≤ n ∧ n • a = 0}` forms an `AddSubgroup A`, and
   every group homomorphism `f : B →+ A` maps torsion elements of `B` into `T`.
2. If `f : B →+ A` is annihilated by some `m ≥ 1` (`∀ b, m • f b = 0`), then
   `f.range ≤ T`.
3. Weight-`3` Hodge numbers: if `h30 = h03` and `h21 = h12` with
   `b3 = h30 + h21 + h12 + h03`, then `b3 = 2 * (h30 + h21)`, so
   `h21 = 0 ↔ b3 = 2 * h30` (note `J³(X)` can still have dimension `h30`!).

What is not formalized: showing the image of the Abel–Jacobi map into `J³(X)`
is torsion for smooth projective complex varieties with `h^{2,1}(X) = 0`.

Credit: @yhay81
-/

namespace OMA.S_mo_348321

theorem main : (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (f : B →+ A), ∃ T : AddSubgroup A, (∀ a : A, a ∈ T ↔ ∃ n : ℕ, 1 ≤ n ∧ n • a = 0) ∧ (∀ b : B, (∃ n : ℕ, 1 ≤ n ∧ n • b = 0) → f b ∈ T) ∧ ((∃ m : ℕ, 1 ≤ m ∧ ∀ b : B, m • f b = 0) → f.range ≤ T)) ∧ (∀ h30 h21 h12 h03 b3 : ℕ, h30 = h03 → h21 = h12 → b3 = h30 + h21 + h12 + h03 → b3 = 2 * (h30 + h21) ∧ (h21 = 0 ↔ b3 = 2 * h30)) := by sorry

end OMA.S_mo_348321
