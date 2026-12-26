import Mathlib

/-!
# Hilbert choice in polymorphic HOL: standard model exists, but choice is not natural

Source: https://mathoverflow.net/questions/488558
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks for categorical semantics of Gordon's higher order logic, which adds the Hilbert
choice operator and Hindley-Milner polymorphism to the Lambek-Scott setting. Scope: this is a
reference request, so no theorem can answer it literally; we prove the semantic fact that governs
any such model. A polymorphic choice operator is a family eps over all nonempty types with
eps alpha P of type alpha. The standard set-theoretic model has such a family satisfying the
HOL select property, but no family of this type at all is natural with respect to isomorphisms of
types. Hence the polymorphic constant cannot be interpreted as a natural transformation as in
parametric or functorial semantics: it must be an arbitrary indexed family, as in Pitts's
set-theoretic semantics of the HOL logic.
-/

namespace OMA.S_mo_488558

def IsSelect (ε : ∀ (α : Type) [Nonempty α], (α → Prop) → α) : Prop :=
  ∀ (α : Type) [Nonempty α] (P : α → Prop) (x : α), P x → P (ε α P)

def IsoNatural (ε : ∀ (α : Type) [Nonempty α], (α → Prop) → α) : Prop :=
  ∀ (α β : Type) [Nonempty α] [Nonempty β] (e : α ≃ β) (P : β → Prop),
    e (ε α (fun a => P (e a))) = ε β P

theorem main :
    (∃ ε : ∀ (α : Type) [Nonempty α], (α → Prop) → α, IsSelect ε) ∧
    (∀ ε : ∀ (α : Type) [Nonempty α], (α → Prop) → α, ¬ IsoNatural ε) := by
  sorry

end OMA.S_mo_488558
