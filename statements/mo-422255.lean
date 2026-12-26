import Mathlib

/-!
# Pi^0_1 singletons of Cantor space are computable

Source: https://mathoverflow.net/questions/422255

The post asks for a Pi^0_2 singleton of minimal arithmetic degree, that is a non arithmetic X in
Cantor space which is the unique solution of a Pi^0_2 formula. main shows why Pi^0_2 is the first
level at which the question can be asked in Cantor space: one level lower there is nothing.
A Pi^0_1 class of Cantor space is the set of infinite paths through a computable tree, given here
by a computable predicate T on finite bit strings (Y is in the class when T holds on every
initial segment of Y; T need not be closed under initial segments). If X is the unique element
of such a class, then X is computable, hence arithmetic, hence not of minimal arithmetic degree.
-/

namespace OMA.S_mo_422255

/-- The initial segment of length n of a point of Cantor space, as a list of bits. -/
def initSeg (X : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map X

theorem main :
    ∀ T : List Bool → Bool, Computable T →
      ∀ X : ℕ → Bool, (∀ n, T (initSeg X n) = true) →
        (∀ Y : ℕ → Bool, (∀ n, T (initSeg Y n) = true) → Y = X) →
        Computable X := by
  sorry

end OMA.S_mo_422255
