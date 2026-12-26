import Mathlib

/-!
Source: https://mathoverflow.net/questions/510948
Credit: @Kay0k1

Conditional finite Adams filtration criterion for the isotropic MBP question. If the homology kernel is in filtration one of a multiplicative endomorphism filtration vanishing at N, all N-fold composites of invisible self maps vanish. Existence of this filtration is open here.
-/

namespace OMA.S_mo_510948

theorem main :
  ∀ (R S : Type) [Ring R] [Ring S] (h : R →+* S) (F : ℕ → Set R) (N : ℕ),
    (1 : R) ∈ F 0 → (∀ x, h x = 0 → x ∈ F 1) →
    (∀ i j x y, x ∈ F i → y ∈ F j → x*y ∈ F (i+j)) →
    (∀ x ∈ F N, x = 0) →
    (∀ l : List R, l.length = N → (∀ x ∈ l, h x = 0) → l.prod = 0) ∧
    (∀ x, h x = 0 → x ^ N = 0) := by
  sorry

end OMA.S_mo_510948
