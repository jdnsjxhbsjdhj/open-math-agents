import Mathlib

/-!
Source: https://mathoverflow.net/questions/422272
Credit: @Kay0k1

Preservation of stationary sets in the approachability ideal under mu+-closed forcing,
with no cardinal arithmetic assumption. The canonical recursion along an initial segment of B
depends only on that segment, so each term is captured although the model is not closed under sequences.
The forcing is represented by the relation C q g, read as: q forces g into the named club.
-/

namespace OMA.S_mo_422272

open Cardinal

theorem main :
    ∀ (κ μ : Cardinal.{0}), κ.IsRegular → aleph0 < κ →
    ∀ (P : Type) [Preorder P] (p0 : P) (C : P → κ.ord.ToType → Prop),
      (∀ s : Set κ.ord.ToType, Cardinal.mk s ≤ μ → ∀ p : s → P, Antitone p →
        (∀ i, p i ≤ p0) → ∃ q, q ≤ p0 ∧ ∀ i, q ≤ p i) →
      (∀ p, p ≤ p0 → ∀ x, ∃ q g, q ≤ p ∧ x < g ∧ C q g) →
      (∀ q g, q ≤ p0 → (∀ x < g, ∃ b q', x < b ∧ b < g ∧ C q' b ∧ q ≤ q') → C q g) →
    ∀ (A : Set κ.ord.ToType) (a : κ.ord.ToType → Set κ.ord.ToType),
      (∀ α, ∃ b, ∀ x ∈ a α, x < b) →
      (∀ h : κ.ord.ToType → κ.ord.ToType, ∃ g ∈ A, ∀ α < g, h α < g) →
      (∀ g ∈ A, ∃ B : Set κ.ord.ToType, B.Nonempty ∧ Cardinal.mk B ≤ μ ∧
        (∀ x ∈ B, x < g) ∧ (∀ x < g, ∃ y ∈ B, x < y) ∧
        (∀ b < g, ∃ α < g, a α = B ∩ Set.Iio b)) →
      ∃ q g, q ≤ p0 ∧ g ∈ A ∧ C q g := by
  sorry

end OMA.S_mo_422272
