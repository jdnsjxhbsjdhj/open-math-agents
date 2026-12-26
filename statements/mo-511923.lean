import Mathlib

/-!
# Coproduct vs. Tensor Symmetric Monoidal Structures on Associative and Commutative Algebras

Source: https://mathoverflow.net/questions/511923

MathOverflow question 511923 considers two symmetric monoidal structures on
`Alg_{E_1}`:
- `A ⊗^(1) B`, the coproduct of `A` and `B` in `Alg_{E_1}`,
- `A ⊗^(∞) B := A ⊗ B`, the underlying tensor product equipped with its
  canonical `E_1`-algebra structure,
and asks for interpolating symmetric monoidal structures `⊗^(n)` making the
square with the coproduct in `Alg_{E_n}` and the forgetful functor
`Alg_{E_n} → Alg_{E_1}` commute.

This statement formalizes the exact `1`-categorical endpoints (`n = 1` and
`n = ∞`) and their distinction, together with the Eckmann-Hilton collapse:
1. For any commutative ring `k` and commutative `k`-algebras `A, B, C`, the
   underlying tensor product `A ⊗[k] B` (with `includeLeft` and `includeRight`)
   satisfies the exact coproduct universal property in `CommAlg_k`:
   `∀ (f : A →ₐ[k] C) (g : B →ₐ[k] C), ∃! h : A ⊗[k] B →ₐ[k] C, h.comp includeLeft = f ∧ h.comp includeRight = g`.
   Thus the forgetful functor `CommAlg_k → Alg_k` carries the coproduct in
   `CommAlg_k` to `A ⊗[k] B` (the `n = ∞` commuting square).
2. In noncommutative `Alg_k` (`n = 1`), `A ⊗[k] B` is **not** the coproduct:
   for `A = B = ℤ[X]` and `C = Matrix (Fin 2) (Fin 2) ℤ`, there exist algebra
   maps `f, g : ℤ[X] →ₐ[ℤ] M₂(ℤ)` (sending `X` to `E₀₁` and `E₁₀`) admitting
   no extension `h : ℤ[X] ⊗[ℤ] ℤ[X] →ₐ[ℤ] M₂(ℤ)` with `h.comp includeLeft = f`
   and `h.comp includeRight = g`, so `⊗^(1)` and `⊗^(∞)` are genuinely distinct.
3. For commutative monoids (`CommMon`), the direct product `A × B` (with `inl`
   and `inr`) satisfies the exact coproduct universal property, while for
   noncommutative monoids `A × B` is not the coproduct (counterexample:
   `A = B = Multiplicative ℤ`, `C = Equiv.Perm (Fin 3)`).
4. Eckmann-Hilton law (underlying `E_1 ⊗ E_1 = E_2` commutation): any two unital
   binary operations `m₁, m₂` on a type `M` sharing a unit `e` and satisfying the
   interchange law coincide and are commutative and associative.

What is not stated: `∞`-categories, spectra, `E_n`-operads, Postnikov
truncations, or the construction of the interpolating structures `⊗^(n)` for
finite `2 ≤ n < ∞`.

Credit: @yhay81
-/

namespace OMA.S_mo_511923

open scoped TensorProduct

universe u

theorem main : (∀ (k A B C : Type u) [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] (f : A →ₐ[k] C) (g : B →ₐ[k] C), ∃! h : (A ⊗[k] B) →ₐ[k] C, h.comp Algebra.TensorProduct.includeLeft = f ∧ h.comp Algebra.TensorProduct.includeRight = g) ∧ (∃ (f g : Polynomial ℤ →ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ), ¬ ∃ h : (Polynomial ℤ ⊗[ℤ] Polynomial ℤ) →ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ, h.comp Algebra.TensorProduct.includeLeft = f ∧ h.comp Algebra.TensorProduct.includeRight = g) ∧ (∀ (A B C : Type u) [CommMonoid A] [CommMonoid B] [CommMonoid C] (f : A →* C) (g : B →* C), ∃! h : A × B →* C, h.comp (MonoidHom.inl A B) = f ∧ h.comp (MonoidHom.inr A B) = g) ∧ (∃ (f g : Multiplicative ℤ →* Equiv.Perm (Fin 3)), ¬ ∃ h : (Multiplicative ℤ × Multiplicative ℤ) →* Equiv.Perm (Fin 3), h.comp (MonoidHom.inl _ _) = f ∧ h.comp (MonoidHom.inr _ _) = g) ∧ (∀ (M : Type u) (e : M) (m₁ m₂ : M → M → M), (∀ x, m₁ e x = x ∧ m₁ x e = x ∧ m₂ e x = x ∧ m₂ x e = x) → (∀ a b c d, m₁ (m₂ a b) (m₂ c d) = m₂ (m₁ a c) (m₁ b d)) → m₁ = m₂ ∧ (∀ a b, m₁ a b = m₁ b a) ∧ (∀ a b c, m₁ (m₁ a b) c = m₁ a (m₁ b c))) := by sorry

end OMA.S_mo_511923
