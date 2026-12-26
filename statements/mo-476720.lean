import Mathlib

/-!
# Mod-`2` Bockstein Sequence `0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0` and Artin–Schreier Map

Source: https://mathoverflow.net/questions/476720 (question body asking how
to compute `H^*_{ét}(X_η, ℤ/2ℤ)` for a regular proper scheme over `ℤ_2` with
singular special fiber `X_s`).

This statement formalizes two exact algebraic building blocks for `ℤ/2ℤ`
étale cohomology in characteristic `2`:
1. **Non-split mod-`2` Bockstein sequence:** the exact sequence
   `0 → ZMod 2 →[×2] ZMod 4 →[cast] ZMod 2 → 0` is short exact (`×2` injective,
   `cast` surjective, `range (×2) = ker cast`) and does not split (no additive
   section `s : ZMod 2 →+ ZMod 4` satisfies `cast ∘ s = id`).
2. **Artin–Schreier operator in characteristic `2`:** for any integral domain
   `R` with `CharP R 2`, the map `℘ : R →+ R`, `x ↦ x ^ 2 - x`, is an additive
   group homomorphism whose kernel is exactly `{0, 1}` (cardinality `2`,
   modeling the constant étale sheaf `ℤ/2ℤ` on `X_s`!).

What is not formalized: absolute purity in mixed characteristic `2`,
nearby/vanishing cycles `RΨ`, or `H^*_{ét}(X_η, ℤ/2ℤ)`.

Credit: @yhay81
-/

namespace OMA.S_mo_476720

theorem main : (let ι : ZMod 2 →+ ZMod 4 := { toFun := fun x ↦ (2 * x.val : ZMod 4), map_zero' := by decide, map_add' := by decide }; let π : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom; Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker ∧ ¬ ∃ s : ZMod 2 →+ ZMod 4, π.comp s = AddMonoidHom.id (ZMod 2)) ∧ (∀ (R : Type) [CommRing R] [IsDomain R] [CharP R 2], let AS : R →+ R := { toFun := fun x ↦ x ^ 2 - x, map_zero' := by simp, map_add' := fun x y ↦ by have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2; rw [add_sq]; linear_combination x * y * h2 }; ∀ x : R, x ∈ AS.ker ↔ x = 0 ∨ x = 1) := by sorry

end OMA.S_mo_476720
