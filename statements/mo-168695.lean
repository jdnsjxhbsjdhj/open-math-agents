import Mathlib

namespace OMA.S_mo_168695

/- Spin d₂ propagation on mod-two homology classes lifting to integral homology. Assume compatibility with multiplication by eta, the row-zero pairing formula and a separating pairing. The row-one differential agrees with the transpose of Sq² on all lifts, hence everywhere for surjective reduction. No row-zero calculation or general lifting assertion. -/

theorem main :
    ∀ (I H K V W : Type) (red : I → H) (eta : K → K)
      (d₀ : I → K) (d₁ : H → K) (sq : V → W)
      (low : K → V → ZMod 2) (high : H → W → ZMod 2),
      (∀ k l, (∀ v, low k v = low l v) → k = l) →
      (∀ k v, low (eta k) v = low k v) →
      (∀ x, d₁ (red x) = eta (d₀ x)) →
      (∀ x v, low (d₀ x) v = high (red x) (sq v)) →
      (∀ x ∈ Set.range red, ∀ v, low (d₁ x) v = high x (sq v)) ∧
      (Function.Surjective red → ∃! d : H → K, ∀ x v, low (d x) v = high x (sq v)) := by
  sorry

end OMA.S_mo_168695
