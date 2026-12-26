import Mathlib

/-!
Source: https://mathoverflow.net/questions/501645
Credit: @Kay0k1

Cofinality for preorder diagrams of sets when each upper comma preorder is nonempty and directed. Restriction gives unique extension of cocones to any set. This sufficient condition does not cover general higher categories.
-/

namespace OMA.S_mo_501645

theorem main :
  ∀ {C D : Type} [Preorder C] [Preorder D] (f : C → D) (hf : Monotone f),
    (∀ d, ∃ c, d ≤ f c) →
    (∀ d i j, d ≤ f i → d ≤ f j → ∃ k, i ≤ k ∧ j ≤ k) →
    ∀ (X : D → Type) (T : Type) (u : ∀ {a b}, a ≤ b → X a → X b),
    (∀ a (x : X a), u (le_refl a) x = x) →
    (∀ {a b c} (h : a ≤ b) (k : b ≤ c) (x : X a), u k (u h x) = u (h.trans k) x) →
    ∀ v : ∀ i, X (f i) → T,
    (∀ i j (h : i ≤ j) x, v j (u (hf h) x) = v i x) →
    ∃! w : ∀ d, X d → T, (∀ a b (h : a ≤ b) x, w b (u h x) = w a x) ∧
      ∀ i, w (f i) = v i := by
  sorry

end OMA.S_mo_501645
