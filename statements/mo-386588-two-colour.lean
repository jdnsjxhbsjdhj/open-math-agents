import Mathlib

/-!
# Ramsey numbers for integers — the exact two-colour threshold

Source: https://mathoverflow.net/questions/386588/ramsey-numbers-for-integers
The second paragraph asks whether 11 is the largest n with f(n) = 2.
This companion to mo-386588 preserves the example formalized by @Genbox
in #82998. See the argument by @jdnsjxhbsjdhj in #169374 and review #122048.
Formalized with OpenAI ChatGPT.

A colouring on all naturals is restricted to 1 ≤ x < n. Every colouring of
that interval extends arbitrarily outside it. A list with no repetitions
represents a finite subset in any order. The one-colour case at 11 fails
already on 1 and 10. This statement concerns only the two-colour question.
-/

namespace OMA.S_mo_386588_two_colour

def Avoids (n : Nat) (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (xs : List Nat), xs.Nodup →
    (∀ x ∈ xs, 0 < x ∧ x < n ∧ c x = b) → xs.sum ≠ n

theorem main :
    (∃ c, Avoids 11 c) ∧
    (¬ Avoids 11 (fun _ => false)) ∧
    (∀ n : Nat, 12 ≤ n → ∀ c, ¬ Avoids n c) := by sorry

end OMA.S_mo_386588_two_colour
