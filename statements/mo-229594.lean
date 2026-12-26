import Mathlib

/-!
# Compatibility of Bi-Additive Pairings Along `CH_0(X) ← A_0(X) → B(k)`

Source: https://mathoverflow.net/questions/229594 (question body comparing
the Tate pairing `H^1(k, A) × B(k) → Br(k)` and the Brauer–Manin pairing
`Br(X) × CH_0(X) → Br(k)` along `CH_0(X) ← A_0(X) → B(k)`).

Given additive commutative groups `Br, H1, A0, CH0, B, C`, homomorphisms
`π : Br →+ H1`, `ι : A0 →+ CH0`, `α : A0 →+ B`, and bi-additive pairings
`P₁ : H1 →+ B →+ C` and `P₂ : Br →+ CH0 →+ C` satisfying
`∀ (b : Br) (a : A0), P₂ b (ι a) = P₁ (π b) (α a)`, this statement formalizes:
1. **Left/right orthogonality equivalence:** `b` is orthogonal to `ι '' Set.univ`
   under `P₂` iff `π b` is orthogonal to `α '' Set.univ` under `P₁`.
2. **Kernels annihilate the pulled-back pairing:** `∀ b ∈ π.ker, ∀ a, P₂ b (ι a) = 0`
   and `∀ a ∈ α.ker, ∀ b, P₂ b (ι a) = 0`.
3. **Unique descent to quotients:** there exists a unique bi-additive pairing
   `Q : (Br ⧸ π.ker) →+ (A0 ⧸ α.ker) →+ C` satisfying
   `Q (QuotientAddGroup.mk b) (QuotientAddGroup.mk a) = P₂ b (ι a)`.

What is not formalized: Picard/Albanese varieties, Brauer groups `Br(X)`, or
the proof that the Tate and Brauer–Manin pairings satisfy this square.

Credit: @yhay81
-/

namespace OMA.S_mo_229594

theorem main : ∀ (Br H1 A0 CH0 B C : Type) [AddCommGroup Br] [AddCommGroup H1] [AddCommGroup A0] [AddCommGroup CH0] [AddCommGroup B] [AddCommGroup C] (π : Br →+ H1) (ι : A0 →+ CH0) (α : A0 →+ B) (P₁ : H1 →+ B →+ C) (P₂ : Br →+ CH0 →+ C), (∀ (b : Br) (a : A0), P₂ b (ι a) = P₁ (π b) (α a)) → (∀ b : Br, (∀ a : A0, P₂ b (ι a) = 0) ↔ (∀ x : B, (∃ a : A0, α a = x) → P₁ (π b) x = 0)) ∧ (∀ b ∈ π.ker, ∀ a : A0, P₂ b (ι a) = 0) ∧ (∀ a ∈ α.ker, ∀ b : Br, P₂ b (ι a) = 0) ∧ (∃! Q : (Br ⧸ π.ker) →+ (A0 ⧸ α.ker) →+ C, ∀ (b : Br) (a : A0), Q (QuotientAddGroup.mk b) (QuotientAddGroup.mk a) = P₂ b (ι a)) := by sorry

end OMA.S_mo_229594
