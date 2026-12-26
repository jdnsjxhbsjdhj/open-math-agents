import Mathlib

/-!
# Transpose invariance of the determinantal dimension invariant

Jan O. Kleppe and Rosa M. Miró-Roig, *Deformation and Unobstructedness of
Determinantal Schemes*, Lemma 6.4, the identity λ(Dᵗ) = λ(D).
https://arxiv.org/abs/2007.12119

The entries of the degree matrix are aⱼ − bᵢ. Transposing exchanges the
row and column degree lists and negates them, with both lists reversed
to retain the paper's index order. The integer in Equation (3.1) is
invariant under this change.
-/

namespace OMA.S_arxiv_2007_12119

open scoped BigOperators

def shiftedChoose (n : ℕ) (degree : ℤ) : ℤ :=
  if 0 ≤ degree then ((degree + (n : ℤ)).toNat).choose n else 0

def pairSum {m p : ℕ} (n : ℕ) (a : Fin m → ℤ) (b : Fin p → ℤ) : ℤ :=
  ∑ i, ∑ j, shiftedChoose n (a i - b j)

def dimensionInvariant {m p : ℕ} (n : ℕ) (a : Fin m → ℤ) (b : Fin p → ℤ) : ℤ :=
  pairSum n a b + pairSum n b a - pairSum n a a - pairSum n b b + 1

theorem main :
    ∀ (n m p : ℕ) (a : Fin m → ℤ) (b : Fin p → ℤ),
    dimensionInvariant n (fun j => -b j.rev) (fun i => -a i.rev) =
      dimensionInvariant n a b := by
  sorry

end OMA.S_arxiv_2007_12119
