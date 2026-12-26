import Mathlib

/-!
# Quotient Isomorphisms of Pairs `(G, H)` and `Aut(ℤ/nℤ) ≃* (ℤ/nℤ)ˣ`

Source: https://mathoverflow.net/questions/456044 (question body on the
morphism `Isom((C₁, H₁, +), (C₂, H₂, +)) → Isom((C₁/H₁, e), (C₂/H₂, e))` for
generalized elliptic curves with level subgroups `H_i ≅ ℤ/nℤ`).

This statement formalizes two exact group-theoretic facts underlying that
forgetful morphism:
1. **Functorial descent to quotients:** for groups `G₁, G₂, G₃` with normal
   subgroups `H₁ ⊴ G₁`, `H₂ ⊴ G₂`, `H₃ ⊴ G₃`, every isomorphism `e : G₁ ≃* G₂`
   satisfying `∀ x, x ∈ H₁ ↔ e x ∈ H₂` induces a unique quotient isomorphism
   `q e : G₁ ⧸ H₁ ≃* G₂ ⧸ H₂` with `q e (mk x) = mk (e x)`.
2. **Finite automorphism group of `ℤ/nℤ`:** for every `n : ℕ` with `1 ≤ n`,
   the additive automorphism group `ZMod n ≃+ ZMod n` is in bijection with
   `(ZMod n)ˣ`, hence has exact finite cardinality `Nat.totient n`.

What is not formalized: generalized elliptic curves, Deligne–Rapoport
II.1.17 / III.2.5, étaleness, or Hilbert-functor representability of `Isom`.

Credit: @yhay81
-/

namespace OMA.S_mo_456044

theorem main : (∀ (G₁ G₂ : Type) [Group G₁] [Group G₂] (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) [H₁.Normal] [H₂.Normal] (e : G₁ ≃* G₂), (∀ x : G₁, x ∈ H₁ ↔ e x ∈ H₂) → ∃! qe : G₁ ⧸ H₁ ≃* G₂ ⧸ H₂, ∀ x : G₁, qe (QuotientGroup.mk x) = QuotientGroup.mk (e x)) ∧ (∀ (n : ℕ), 1 ≤ n → Nonempty ((ZMod n ≃+ ZMod n) ≃ (ZMod n)ˣ) ∧ Nat.card (ZMod n ≃+ ZMod n) = Nat.totient n) := by sorry

end OMA.S_mo_456044
