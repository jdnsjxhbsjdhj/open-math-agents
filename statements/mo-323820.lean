import Mathlib

/- Strict extension for chosen finite meets in thin categories. Formal top and binary meet expressions are ordered via evaluation. Any map preserving these operations up to mutual inequality in a preorder extends uniquely on the nose and respects the induced order. No higher coherent fillers or general infinity categories. -/
namespace OMA.S_mo_323820

inductive ExprM (A : Type) where
  | atom : A → ExprM A
  | unit : ExprM A
  | pair : ExprM A → ExprM A → ExprM A

def ev {A B : Type} (f : A → B) (v : B) (n : B → B → B) : ExprM A → B
  | .atom a => f a
  | .unit => v
  | .pair a b => n (ev f v n a) (ev f v n b)

theorem main : ∀ (A B : Type) [Preorder A] [Preorder B] (u : A) (v : B)
    (m : A → A → A) (n : B → B → B)
    (mono : ∀ a b c d, a ≤ c → b ≤ d → n a b ≤ n c d)
    (f : A → B) (hf : Monotone f) (ht : f u ≤ v ∧ v ≤ f u)
    (hm : ∀ a b, f (m a b) ≤ n (f a) (f b) ∧ n (f a) (f b) ≤ f (m a b)),
    ∃! F : ExprM A → B, (∀ a, F (.atom a) = f a) ∧ F .unit = v ∧
      (∀ a b, F (.pair a b) = n (F a) (F b)) ∧
      ∀ a b, ev id u m a ≤ ev id u m b → F a ≤ F b := by
  sorry

end OMA.S_mo_323820
