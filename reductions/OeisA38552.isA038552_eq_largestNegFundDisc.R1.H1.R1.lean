import OMAReductions.R_OeisA38552_isA038552_eq_largestNegFundDisc_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_OeisA38552_isA038552_eq_largestNegFundDisc_R1_H1_R1

open NumberField Polynomial OeisA38552
open scoped nonZeroDivisors
open NumberField Module Polynomial
open NumberField Module
open NumberField NumberField.InfinitePlace Ideal Module Real Nat
open OeisA38552 NumberField Polynomial

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → Even n → IsA038552 n k → k % 4 = 3

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → Even n → IsA038552 n k → k % 4 = 3

theorem main : H1 → H2 → OMA.R_OeisA38552_isA038552_eq_largestNegFundDisc_R1.H1 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_OeisA38552_isA038552_eq_largestNegFundDisc_R1_H1_R1
