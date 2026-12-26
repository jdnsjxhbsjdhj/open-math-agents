import Mathlib

/-!
# Short Exact Sequence Splitting Equivalences, `ℤ/m ⊗ ℤ/n`, and Non-Splitting Counterexample

Source: https://mathoverflow.net/questions/453118

This file formalizes the algebraic splitting theory and explicit torsion computation underlying
the Künneth short exact sequence discussed in MathOverflow 453118 (*Maps in the Künneth theorem
for K-theory of C*-algebras*):
1. **Splitting Lemma and `σ(x) = 0` criterion (question 1):**
   For any short exact sequence `0 → A →[α] B →[σ] C → 0` of abelian groups (`α` injective,
   `σ.ker = α.range`, `σ` surjective):
   - A left splitting (retraction `r : B →+ A` with `r.comp α = id`) exists if and only if a
     right splitting (section `s : C →+ B` with `σ.comp s = id`) exists.
   - Given a section `s` of `σ`, there is a unique retraction `r : B →+ A` satisfying
     `∀ b, α (r b) + s (σ b) = b`, and it induces an explicit isomorphism `e : B ≃+ A × C`
     with `e b = (r b, σ b)` and `e.symm (a, c) = α a + s c`.
   - Under this splitting, `σ b = 0 ↔ α (r b) = b` (and always `σ b = 0 ↔ b ∈ α.range`).
2. **Classification of all splittings (explaining unnaturality in question 2):**
   Given one section `s₀ : C →+ B` of `σ`, the set of all sections
   `{ s : C →+ B // σ.comp s = id }` is in bijection with `C →+ A` via `f ↦ s₀ + α.comp f`
   (matching the freedom in choosing `α⁻¹` in the Künneth theorem).
3. **Explicit tensor computation `ℤ/mℤ ⊗_ℤ ℤ/nℤ ≃+ ℤ/gcd(m, n)ℤ`:**
   For all `m, n : ℕ`, prove `Nonempty (TensorProduct ℤ (ZMod m) (ZMod n) ≃+ ZMod (Nat.gcd m n))`.
4. **Non-splitting counterexample:**
   The short exact sequence `0 → ZMod 2 →[·2] ZMod 4 →[castHom] ZMod 2 → 0` is exact, yet admits
   neither a retraction `r : ZMod 4 →+ ZMod 2` nor a section `s : ZMod 2 →+ ZMod 4`.

Conventions:
- Uses `AddMonoidHom`, `AddEquiv`, `TensorProduct`, and `ZMod` from Mathlib.

What is not stated:
- `C*`-algebra K-theory, the bootstrap class, `KK`-theory, and the full Künneth theorem for
  tensor products of `C*`-algebras are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_453118

universe u

open scoped TensorProduct

/-- Inclusion `ZMod 2 →+ ZMod 4` sending `x ↦ 2 * x.val`. -/
def mul2Mod4 : ZMod 2 →+ ZMod 4 where
  toFun x := (2 * x.val : ZMod 4)
  map_zero' := rfl
  map_add' a b := by fin_cases a <;> fin_cases b <;> decide

/-- Canonical reduction `ZMod 4 →+ ZMod 2`. -/
def redMod2 : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)).toAddMonoidHom

/-- Splitting Lemma, classification of splittings, `ZMod m ⊗ ZMod n ≃+ ZMod (gcd m n)`, and the
non-splitting short exact sequence `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`. -/
theorem main : (∀ (A B C : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (α : A →+ B) (σ : B →+ C), Function.Injective α → σ.ker = α.range → Function.Surjective σ → ((∃ r : B →+ A, r.comp α = AddMonoidHom.id A) ↔ (∃ s : C →+ B, σ.comp s = AddMonoidHom.id C)) ∧ (∀ s : C →+ B, σ.comp s = AddMonoidHom.id C → ∃! r : B →+ A, ∀ b : B, α (r b) + s (σ b) = b) ∧ (∀ (r : B →+ A) (s : C →+ B), (∀ b : B, α (r b) + s (σ b) = b) → r.comp α = AddMonoidHom.id A ∧ σ.comp s = AddMonoidHom.id C ∧ (∃ e : B ≃+ A × C, (∀ b, e b = (r b, σ b)) ∧ ∀ p, e.symm p = α p.1 + s p.2) ∧ ∀ b : B, σ b = 0 ↔ α (r b) = b) ∧ (∀ s₀ : C →+ B, σ.comp s₀ = AddMonoidHom.id C → ∃ e : (C →+ A) ≃ { s : C →+ B // σ.comp s = AddMonoidHom.id C }, ∀ f c, (e f).1 c = s₀ c + α (f c))) ∧ (∀ m n : ℕ, Nonempty (TensorProduct ℤ (ZMod m) (ZMod n) ≃+ ZMod (Nat.gcd m n))) ∧ (Function.Injective mul2Mod4 ∧ redMod2.ker = mul2Mod4.range ∧ Function.Surjective redMod2 ∧ ¬ (∃ r : ZMod 4 →+ ZMod 2, r.comp mul2Mod4 = AddMonoidHom.id (ZMod 2)) ∧ ¬ (∃ s : ZMod 2 →+ ZMod 4, redMod2.comp s = AddMonoidHom.id (ZMod 2))) := by sorry

end OMA.S_mo_453118
