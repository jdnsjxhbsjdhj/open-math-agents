import Mathlib

namespace OMA.S_mo_302521

/- External products of generating families generate the target if external products of arbitrary objects generate it and the product preserves shifts, cone triangles and retracts separately. The proof uses the object-level closure rules for thick generation. The density hypothesis and its application to particular degenerations remain geometric inputs. -/
structure Rules (A : Type) where
  shift : A → ℤ → A
  triangle : A → A → A → Prop
  retract : A → A → Prop

def ClosedUnder {A : Type} (R : Rules A) (P : A → Prop) : Prop :=
  (∀ a n, P a → P (R.shift a n)) ∧
  (∀ a b c, R.triangle a b c → P a → P b → P c) ∧
  (∀ a b, R.retract a b → P b → P a)

def Generates {A : Type} (R : Rules A) (S : A → Prop) : Prop :=
  ∀ P, ClosedUnder R P → (∀ a, S a → P a) → ∀ a, P a

def ExactOnObjects {A B : Type} (R : Rules A) (T : Rules B) (F : A → B) : Prop :=
  (∀ a n, F (R.shift a n) = T.shift (F a) n) ∧
  (∀ a b c, R.triangle a b c → T.triangle (F a) (F b) (F c)) ∧
  (∀ a b, R.retract a b → T.retract (F a) (F b))

theorem main : ∀ (A B C : Type) (R : Rules A) (S : Rules B) (T : Rules C)
    (U : A → Prop) (V : B → Prop) (box : A → B → C),
    Generates R U → Generates S V →
    (∀ a, ExactOnObjects S T (box a)) →
    (∀ b, ExactOnObjects R T (fun a => box a b)) →
    Generates T (fun c => ∃ a b, box a b = c) →
    Generates T (fun c => ∃ a b, U a ∧ V b ∧ box a b = c) := by sorry

end OMA.S_mo_302521
