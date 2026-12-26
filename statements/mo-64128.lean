import Mathlib

/-!
# Satake Compactification Strata Codimensions and `dim Sym_g(K) = g(g + 1) / 2`

Source: https://mathoverflow.net/questions/64128 (question body on the Satake
compactification `Ā_g = A_g ⊔ Ā_{g-1}` and the codimensions/normal cones of
boundary strata `Ā_r ⊂ Ā_g`).

This statement formalizes two exact algebraic pillars:
1. **Dimension of symmetric matrices `Sym_g(K)`:** for any field `K` and
   `g : ℕ`, the submodule `Sym g K := {M : Matrix (Fin g) (Fin g) K | Mᵀ = M}`
   (tangent space of `A_g`, the Siegel upper half-space `ℍ_g`) has exact
   dimension `Module.finrank K (Sym g K) = g * (g + 1) / 2`.
2. **Satake stratification codimensions:** defining `dimA g := g * (g + 1) / 2`,
   for all `r ≤ g`, `dimA r ≤ dimA g` (strict when `r < g`),
   `dimA g - dimA r = (g - r) * (g + r + 1) / 2`, and in particular the divisor
   boundary `A_{g-1} ⊂ Ā_g` (`1 ≤ g`) has codimension `g` (while `Ā_1 ⊂ Ā_g`
   has codimension `(g - 1) * (g + 2) / 2`).

What is not formalized: the projectivized normal cones (Kummer varieties for
`A_{g-1}` and higher strata) or toroidal compactifications of `A_g`.

Credit: @yhay81
-/

namespace OMA.S_mo_64128

theorem main : (∀ (K : Type) [Field K] (g : ℕ), let Sym : Submodule K (Matrix (Fin g) (Fin g) K) := { carrier := {M | M.transpose = M}, add_mem' := fun ha hb ↦ by simp only [Set.mem_ofPred_eq, Matrix.transpose_add] at *; rw [ha, hb], zero_mem' := by simp, smul_mem' := fun c M hM ↦ by simp only [Set.mem_ofPred_eq, Matrix.transpose_smul] at *; rw [hM] }; Module.finrank K Sym = g * (g + 1) / 2) ∧ (let dimA : ℕ → ℕ := fun g ↦ g * (g + 1) / 2; (∀ r g : ℕ, r ≤ g → dimA r ≤ dimA g ∧ (r < g → dimA r < dimA g) ∧ dimA g - dimA r = (g - r) * (g + r + 1) / 2) ∧ (∀ g : ℕ, 1 ≤ g → dimA g - dimA (g - 1) = g)) := by sorry

end OMA.S_mo_64128
