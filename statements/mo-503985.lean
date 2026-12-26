import Mathlib

/-!
# The Dual-Group Semidirect Product `N ⋊ H` and Trivial-Action Reduction to `N × H`

Source: https://mathoverflow.net/questions/503985 (question body recalling
that the `ℓ`-adic geometric Satake dual group over a subfield `k ⊂ ℂ` is
`G^∨ ⋊ 𝔾_m`, whereas over `ℂ` the `𝔾_m`-factor splits off).

For any groups `N, H` and action homomorphism `φ : H →* MulAut N`, let
`S := SemidirectProduct N H φ`. This statement formalizes:
1. **Split short exact sequence `1 → N → S → H → 1`:** `SemidirectProduct.inl`
   is injective, `SemidirectProduct.rightHom` is surjective, and
   `SemidirectProduct.inl.range = SemidirectProduct.rightHom.ker`.
2. **Conjugation law:** for all `h : H` and `n : N`,
   `SemidirectProduct.inr h * SemidirectProduct.inl n * (SemidirectProduct.inr h)⁻¹ = SemidirectProduct.inl (φ h n)`.
3. **Reduction to a direct product when `φ = 1`:** when `φ = 1` (the trivial
   action), there is a group isomorphism `SemidirectProduct N H 1 ≃* N × H`.

What is not formalized: the `ℓ`-adic Satake category over a non-algebraically
closed field `k`, Tannakian reconstruction, or Zhu's Lemma 5.5.14.

Credit: @yhay81
-/

namespace OMA.S_mo_503985

theorem main : ∀ (N H : Type) [Group N] [Group H] (φ : H →* MulAut N), Function.Injective (SemidirectProduct.inl : N →* SemidirectProduct N H φ) ∧ Function.Surjective (SemidirectProduct.rightHom : SemidirectProduct N H φ →* H) ∧ (SemidirectProduct.inl : N →* SemidirectProduct N H φ).range = (SemidirectProduct.rightHom : SemidirectProduct N H φ →* H).ker ∧ (∀ (h : H) (n : N), (SemidirectProduct.inr h : SemidirectProduct N H φ) * (SemidirectProduct.inl n : SemidirectProduct N H φ) * (SemidirectProduct.inr h : SemidirectProduct N H φ)⁻¹ = (SemidirectProduct.inl (φ h n) : SemidirectProduct N H φ)) ∧ (φ = 1 → Nonempty (SemidirectProduct N H φ ≃* N × H)) := by sorry

end OMA.S_mo_503985
