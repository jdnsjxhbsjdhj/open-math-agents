import Mathlib

/-!
# Perverse `t`-Structure Shift Invariance and Middle-Perversity Arithmetic

Source: https://mathoverflow.net/questions/58146 (question body on defining
the perverse `t`-structure in an arithmetic setting, `t`-exactness of `f^*[d]`
for smooth morphisms of relative dimension `d`, and affine Lefschetz).

Model the core monotonicity and orthogonality axioms of a `t`-structure on a
type `C` of objects by predicates `le0, ge0 : ℤ → C → Prop` satisfying:
1. `∀ n X, le0 n X → le0 (n + 1) X`,
2. `∀ n X, ge0 n X → ge0 (n - 1) X`,
3. `∀ n X Y, le0 n X → ge0 (n + 1) Y → Hom0 X Y` (where `Hom0 : C → C → Prop`
   models `Hom(X, Y) = 0`).
Then for ANY integer shift `d : ℤ` (modeling `[d]` in `f^*[d]`!), the shifted
pair `(fun n X ↦ le0 (n + d) X, fun n X ↦ ge0 (n + d) X)` preserves all three
`t`-structure axioms, and shifting by `d` followed by `-d` recovers `(le0, ge0)`.
Moreover, the middle perversity `p(s) := -s` satisfies `p(s + d) = p(s) - d`
and `p(s) + p(s) = -2 * s`.

What is not formalized: Gabber's relative purity theorem, constructibility
stability under six functors, or the perverse `t`-structure on `D^b_c(S, ℚ_ℓ)`.

Credit: @yhay81
-/

namespace OMA.S_mo_58146

theorem main : (∀ (C : Type) (le0 ge0 : ℤ → C → Prop) (Hom0 : C → C → Prop) (d : ℤ), (∀ n X, le0 n X → le0 (n + 1) X) → (∀ n X, ge0 n X → ge0 (n - 1) X) → (∀ n X Y, le0 n X → ge0 (n + 1) Y → Hom0 X Y) → let le' : ℤ → C → Prop := fun n X ↦ le0 (n + d) X; let ge' : ℤ → C → Prop := fun n X ↦ ge0 (n + d) X; (∀ n X, le' n X → le' (n + 1) X) ∧ (∀ n X, ge' n X → ge' (n - 1) X) ∧ (∀ n X Y, le' n X → ge' (n + 1) Y → Hom0 X Y) ∧ (∀ n X, le' (n - d) X ↔ le0 n X) ∧ (∀ n X, ge' (n - d) X ↔ ge0 n X)) ∧ (∀ s d : ℤ, -(s + d) = -s - d ∧ (-s) + (-s) = -2 * s) := by sorry

end OMA.S_mo_58146
