/-
Opposite slope and Hodge filtrations and splitting of two-step flags

Source: https://mathoverflow.net/questions/337878
For a smooth projective variety X / Z_p with ordinary mod-p reduction X_0, the
question compares the slope filtration on H^i_cris(X_0 / Z_p) with the Hodge
filtration on H^i_dR(X' / Z_p) under the canonical comparison isomorphism.

We formalize the exact linear-algebraic criterion for filtrations, opposite
splittings, and preservation of flags under linear isomorphisms:
1. Two-step complementary filtrations (splitting): for any field K,
   finite-dimensional K-vector space V, and subspaces S, F <= V (modeling a
   slope step and a Hodge step),
     (S ⊔ F = ⊤ ∧ S ⊓ F = ⊥) ↔
       (Module.finrank K S + Module.finrank K F = Module.finrank K V ∧ S ⊓ F = ⊥),
   and in that case V is canonically linearly equivalent to S x F.
2. Preserving both filtrations vs preserving one: for a matrix A : Matrix (Fin 2) (Fin 2) K
   acting on K^2 by A.mulVec:
   - A preserves the Hodge line span {e_0} iff A 1 0 = 0 (upper triangular);
   - A preserves the opposite slope line span {e_1} iff A 0 1 = 0 (lower triangular);
   - A preserves BOTH lines iff A is diagonal (A 1 0 = 0 ∧ A 0 1 = 0).
3. Explicit failure of simultaneous filteredness: over ANY field K, the
   unipotent shear matrix A = ![![1, 1], ![0, 1]] is invertible (det A = 1),
   preserves the Hodge line span {e_0}, yet does NOT preserve the opposite
   slope line span {e_1} (so no non-diagonal change of lift preserves both
   lines simultaneously).

Not formalized: crystalline-de Rham comparison isomorphism and existence of
ordinary varieties over F_p without any Hodge-slope-filtered lift over Z_p.

Conventions: Fields K and vector spaces V live in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_337878

/-- Standard basis vector e_i in Fin 2 -> K. -/
def stdE {K : Type u} [Field K] (i : Fin 2) : Fin 2 → K :=
  fun j => if j = i then 1 else 0

theorem main : (∀ (K : Type u) [Field K] (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (S F : Submodule K V), ((S ⊔ F = ⊤ ∧ S ⊓ F = ⊥) ↔ (Module.finrank K S + Module.finrank K F = Module.finrank K V ∧ S ⊓ F = ⊥)) ∧ (S ⊔ F = ⊤ ∧ S ⊓ F = ⊥ → Nonempty ((S × F) ≃ₗ[K] V))) ∧ (∀ (K : Type u) [Field K] (A : Matrix (Fin 2) (Fin 2) K), ((∀ c : K, ∃ d : K, A.mulVec (c • stdE 0) = d • stdE 0) ↔ A 1 0 = 0) ∧ ((∀ c : K, ∃ d : K, A.mulVec (c • stdE 1) = d • stdE 1) ↔ A 0 1 = 0) ∧ ((∀ c : K, ∃ d : K, A.mulVec (c • stdE 0) = d • stdE 0) ∧ (∀ c : K, ∃ d : K, A.mulVec (c • stdE 1) = d • stdE 1) ↔ A 1 0 = 0 ∧ A 0 1 = 0)) ∧ (∀ (K : Type u) [Field K], let U : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1, 1], ![0, 1]]; U.det = 1 ∧ (∀ c : K, ∃ d : K, U.mulVec (c • stdE 0) = d • stdE 0) ∧ ¬ (∀ c : K, ∃ d : K, U.mulVec (c • stdE 1) = d • stdE 1)) := by sorry

end OMA.S_mo_337878
