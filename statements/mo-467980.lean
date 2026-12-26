import Mathlib

/-!
# Monadic proofs of equality versus path induction

Source: https://mathoverflow.net/questions/467980
Credit: @Kay0k1

A monadic proof of an equality a = b is an element of M (PLift (a = b)) for a lawful monad M.
Such proofs always form a category. They satisfy path induction, the elimination rule of HoTT
identity types, exactly when the monad adds no proof-relevant content.
-/

namespace OMA.S_mo_467980

abbrev Hom (M : Type → Type) {A : Type} (a b : A) : Type := M (PLift (a = b))

def refl (M : Type → Type) [Monad M] {A : Type} (a : A) : Hom M a a := pure ⟨rfl⟩

def comp {M : Type → Type} [Monad M] {A : Type} {a b c : A}
    (h : Hom M a b) (k : Hom M b c) : Hom M a c :=
  h >>= fun p => k >>= fun q => pure ⟨p.down.trans q.down⟩

def PathInduction (M : Type → Type) [Monad M] (A : Type) : Prop :=
  ∀ (a : A) (P : (b : A) → Hom M a b → Prop), P a (refl M a) → ∀ (b : A) (h : Hom M a b), P b h

theorem main :
    (∀ (M : Type → Type) [Monad M] [LawfulMonad M] (A : Type),
      (∀ (a b : A) (h : Hom M a b), comp (refl M a) h = h) ∧
      (∀ (a b : A) (h : Hom M a b), comp h (refl M b) = h) ∧
      (∀ (a b c d : A) (f : Hom M a b) (g : Hom M b c) (h : Hom M c d),
        comp (comp f g) h = comp f (comp g h))) ∧
    (∀ (M : Type → Type) [Monad M] [LawfulMonad M] (A : Type) [Nonempty A],
      PathInduction M A ↔
        (∀ (a b : A), Hom M a b → a = b) ∧ Subsingleton (M Unit)) ∧
    (∀ (A : Type) [Nonempty A], ¬ PathInduction Option A ∧ ¬ PathInduction List A) := by
  sorry

end OMA.S_mo_467980
