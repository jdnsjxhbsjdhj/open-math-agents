import Mathlib

/-!
Source: https://mathoverflow.net/questions/456061
Credit: @Kay0k1

Bordism transfer criterion. For additive pushforward f and transverse pullback t, local nilpotence of the degree-one error id − ft gives integral surjectivity and an explicit finite correction by successive transfers. The raw transfer works exactly on the error kernel. No geometric filtration or transversality theorem is assumed proved.
-/

namespace OMA.S_mo_456061

def err {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (t : B →+ A) (b : B) : B := b - f (t b)

def liftSum {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (t : B →+ A) : ℕ → B → A
  | 0, _ => 0
  | n+1, b => t b + liftSum f t n (err f t b)

theorem main :
  ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (t : B →+ A),
    (∀ b, ∃ n : ℕ, (err f t)^[n] b = 0) →
    Function.Surjective f ∧ (∀ b, f (t b) = b ↔ err f t b = 0) ∧
    ∀ n b, f (liftSum f t n b) = b - (err f t)^[n] b := by
  sorry

end OMA.S_mo_456061
