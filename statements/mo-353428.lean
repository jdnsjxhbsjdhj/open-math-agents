import Mathlib

/-!
Source: https://mathoverflow.net/questions/353428
Credit: @Kay0k1

The axioms proposed in the post force full class Separation and class Replacement on the well-founded sets.
-/

namespace OMA.S_mo_353428

variable {C : Type}

def IsSet (m : C → C → Prop) (x : C) : Prop := ∃ y, m x y

def Upair (m : C → C → Prop) (p a b : C) : Prop := ∀ w, m w p ↔ w = a ∨ w = b

def Pair (m : C → C → Prop) (q a b : C) : Prop :=
  ∀ w, m w q ↔ Upair m w a a ∨ Upair m w a b

def Rel (m : C → C → Prop) (F a b : C) : Prop := ∃ p, m p F ∧ Pair m p a b

def WF (m : C → C → Prop) (x : C) : Prop :=
  ¬ ∃ d, (∃ w, m w x ∧ m w d) ∧ ∀ u, m u d → ∃ n, m n d ∧ m n u

def Bij (m : C → C → Prop) (F x y : C) : Prop :=
  (∀ a, m a x → ∃ b, m b y ∧ Rel m F a b ∧ ∀ c, m c y → Rel m F a c → c = b) ∧
  (∀ b, m b y → ∃ a, m a x ∧ Rel m F a b ∧ ∀ c, m c x → Rel m F c b → c = a)

theorem main :
  ∀ (C : Type) (m : C → C → Prop),
    (∀ a b, (∀ z, m z a ↔ m z b) → a = b) →
    (∃ e, IsSet m e ∧ ∀ w, ¬ m w e) →
    (∀ a b, IsSet m a → IsSet m b → ∃ p, IsSet m p ∧ Upair m p a b) →
    (∀ p t, IsSet m p → IsSet m t → ∃ s, IsSet m s ∧
      ∀ a, m a s ↔ IsSet m a ∧ ∃ q, m q p ∧ Pair m q a t) →
    (∀ x, IsSet m x → ∃ P, IsSet m P ∧ ∀ y, m y P ↔ IsSet m y ∧ ∀ w, m w y → m w x) →
    (∀ x, IsSet m x → ∃ u, IsSet m u ∧ ∀ w, m w u ↔ ∃ y, m y x ∧ m w y) →
    (∀ d a, ∃ e, ∀ w, m w e ↔ IsSet m w ∧ (m w d ∨ w = a)) →
    (∀ x z s t, ∃ T, ∀ q, m q T ↔ IsSet m q ∧
      ∃ a, (m a z ∧ Pair m q a s) ∨ (m a x ∧ ¬ m a z ∧ Pair m q a t)) →
    (∀ x T, ∃ G, ∀ p, m p G ↔ IsSet m p ∧
      ∃ a q, m a x ∧ m q T ∧ (∃ t, IsSet m t ∧ Pair m q a t) ∧ Pair m p a q) →
    (∀ x F, ∃ Y, ∀ b, m b Y ↔ IsSet m b ∧ ∃ a, m a x ∧ Rel m F a b) →
    (∀ x F b, ∃ s, ∀ a, m a s ↔ IsSet m a ∧ (m a x ∧ Rel m F a b)) →
    (∀ x F Y, ∃ Q, ∀ s, m s Q ↔ IsSet m s ∧
      ∃ b, m b Y ∧ ∀ a, m a s ↔ m a x ∧ Rel m F a b) →
    (∀ x F Q Y, ∃ H, ∀ p, m p H ↔ IsSet m p ∧
      ∃ s b, m s Q ∧ m b Y ∧ (∀ a, m a s ↔ m a x ∧ Rel m F a b) ∧ Pair m p s b) →
    (∀ x y F, WF m x → WF m y → IsSet m x → Bij m F x y → IsSet m y) →
    (∀ x, IsSet m x → WF m x → ∀ z, (∀ w, m w z → m w x) → IsSet m z ∧ WF m z) ∧
    (∀ x F, IsSet m x → WF m x →
      (∀ a, m a x → ∃ b, IsSet m b ∧ WF m b ∧ Rel m F a b ∧
        ∀ c, IsSet m c → Rel m F a c → c = b) →
      ∃ Y, IsSet m Y ∧ WF m Y ∧ ∀ b, m b Y ↔ IsSet m b ∧ ∃ a, m a x ∧ Rel m F a b) ∧
    (∀ x, IsSet m x → WF m x → ∃ P, IsSet m P ∧ WF m P ∧ ∀ y, m y P ↔ ∀ w, m w y → m w x) ∧
    (∀ x, IsSet m x → WF m x → ∃ u, IsSet m u ∧ WF m u ∧ ∀ w, m w u ↔ ∃ y, m y x ∧ m w y) ∧
    (∀ a b, IsSet m a → WF m a → IsSet m b → WF m b →
      ∃ p, IsSet m p ∧ WF m p ∧ Upair m p a b) ∧
    (∀ x, WF m x → ∀ a, m a x → WF m a) ∧
    (∀ x, WF m x → (∃ a, m a x) → ∃ a, m a x ∧ ∀ w, m w a → ¬ m w x) := by
  sorry

end OMA.S_mo_353428
