import Mathlib

namespace OMA.S_mo_498068

/- For a groupoid over a group with unique lifts from each source, reconstruct a left action and identify every arrow with its source and label. This is the ordinary groupoid case of the simplicial pullback condition. Stack descent and higher coherence are outside the result. -/

structure Lifts (G X A : Type) [Group G] where
  src : A → X
  tgt : A → X
  label : A → G
  lift : X → G → A
  start : ∀ x g, src (lift x g) = x
  mark : ∀ x g, label (lift x g) = g
  unique : ∀ a, lift (src a) (label a) = a
  unit : ∀ x, ∃ a, src a = x ∧ label a = 1 ∧ tgt a = x
  comp : ∀ a b, tgt a = src b → ∃ c,
    src c = src a ∧ label c = label b * label a ∧ tgt c = tgt b

theorem main : ∀ (G X A : Type) [Group G] (L : Lifts G X A),
    Function.Bijective (fun a => (L.src a, L.label a)) ∧
    ∃ act : G → X → X, (∀ a, L.tgt a = act (L.label a) (L.src a)) ∧
      (∀ x, act 1 x = x) ∧ ∀ g h x, act (g * h) x = act g (act h x) := by sorry

end OMA.S_mo_498068
