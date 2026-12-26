import Mathlib

/-!
Source: https://mathoverflow.net/questions/247178
Credit: @Kay0k1

Pointed connected coreflection for directed graphs of objects and arrows. Every pointed graph map from a zigzag-connected source factors uniquely through the basepoint component. No higher categorical model structure is constructed.
-/

namespace OMA.S_mo_247178

def Zig {X : Type} (R : X → X → Prop) :=
  Relation.ReflTransGen (fun a b => R a b ∨ R b a)

theorem main :
  ∀ {X Y : Type} (R : X → X → Prop) (S : Y → Y → Prop)
    (x : X) (y : Y) (f : X → Y), f x = y →
    (∀ a b, R a b → S (f a) (f b)) →
    (∀ a, Zig R x a) →
    ∃! g : X → {b // Zig S y b},
      (g x = ⟨y, Relation.ReflTransGen.refl⟩) ∧
      (∀ a b, R a b → S (g a).val (g b).val) ∧ ∀ a, (g a).val = f a := by
  sorry

end OMA.S_mo_247178
