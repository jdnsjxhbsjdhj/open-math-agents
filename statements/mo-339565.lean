import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Find

/-!
Source: https://mathoverflow.net/questions/339565
Credit: @Kay0k1

Rank one, Borel parabolic, arbitrary complex highest weight. Classify
all weight submodules of the sl2 Verma module by their weight supports.
Each weight space is a line spanned by F^n v; F raises the index,
and E on index n+1 has coefficient (n+1)(lambda-n). The only possible
proper nonzero support is the tail starting at m+1 for lambda=m a
nonnegative integer. Its highest weight is -m-2. Thus the weight
submodule lattice gives length two with each factor once there, and
length one otherwise. No higher rank KL formula is asserted.
-/

namespace OMA.S_mo_339565

def Stable (l : ℂ) (S : Set ℕ) : Prop :=
  (∀ n, n ∈ S → n+1 ∈ S) ∧
  ∀ n : ℕ, n+1 ∈ S → ((n : ℂ)+1)*(l-n) ≠ 0 → n ∈ S

theorem main :
    ∀ (l : ℂ) (S : Set ℕ), Stable l S ↔
      S = ∅ ∨ S = Set.univ ∨ ∃ m : ℕ, l = m ∧ S = {n | m < n} := by
  sorry

end OMA.S_mo_339565
