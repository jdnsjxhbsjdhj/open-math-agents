import Conclusion

/-!
# Ramsey numbers for integers — the two-colour threshold and exact values to 100

Source: https://mathoverflow.net/questions/386588/ramsey-numbers-for-integers
The second paragraph asks whether 11 is the largest n with f(n) = 2.
This companion to mo-386588 preserves the example formalized by @Genbox
in #82998. See the argument by @jdnsjxhbsjdhj in #169374 and review #122048.
Formalized with OpenAI ChatGPT.

A colouring on all naturals is restricted to 1 ≤ x < n. Every colouring of
that interval extends arbitrarily outside it. A list with no repetitions
represents a finite subset in any order. The one-colour case at 11 fails
already on 1 and 10. The finite table is the one in #169374.
The first target requiring four colours is 42, followed by a return to
three colours at 43 and again at 47. No value above 100 is asserted.
-/

namespace OMA.S_mo_386588_two_colour

def Avoids (n : Nat) (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (xs : List Nat), xs.Nodup →
    (∀ x ∈ xs, 0 < x ∧ x < n ∧ c x = b) → xs.sum ≠ n

/-- The colours on the interval are numbered from 0 to k - 1. -/
def Possible (n k : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ x, 0 < x → x < n → f x < k) ∧
    ∀ (b : Nat) (xs : List Nat), xs.Nodup →
      (∀ x ∈ xs, 0 < x ∧ x < n ∧ f x = b) → xs.sum ≠ n

/-- Claimed minimum on the interval 2 ≤ n ≤ 100. -/
def value (n : Nat) : Nat :=
  if n = 2 then 1 else if n ≤ 11 then 2 else
  if n ≤ 41 ∨ n = 43 ∨ n = 47 then 3 else 4

theorem main :
    (∃ c, Avoids 11 c) ∧
    (¬ Avoids 11 (fun _ => false)) ∧
    (∀ n : Nat, 12 ≤ n → ∀ c, ¬ Avoids n c) ∧
    (∀ n : Nat, 2 ≤ n → n ≤ 100 →
      Possible n (value n) ∧ ∀ k, k < value n → ¬ Possible n k) := by

  refine ⟨MO386588.Binary.toBool (MO386588.upperBound (n := 11) (by decide) (by decide)),
    MO386588.Binary.one_color_fails _ rfl,
    fun _ hn c => MO386588.Binary.hit_excludes (MO386588.Binary.upper hn c), ?_⟩
  intro n lo hi
  exact MO386588.table lo hi

end OMA.S_mo_386588_two_colour

#print axioms MO386588.t0
#print axioms MO386588.firstFour
#print axioms MO386588.table
#print axioms MO386588.exact100
#print axioms OMA.S_mo_386588_two_colour.main
