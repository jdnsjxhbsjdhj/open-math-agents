import FormalConjectures.Wikipedia.LanderParkinAndSelfridgeConjecture

/-! Reduction of the Lander–Parkin–Selfridge conjecture by splitting on the exponent.
Credit: @bigdegenenergy.

H1 (provable now): the case k ≤ 4. For k ≤ 2 use n, m ≥ 1. For k = 3, n + m ≤ 2 forces
x^3 = y^3 with x ≠ y, which is impossible. For k = 4, n + m ≤ 3 reduces to x^4 = y^4 or to
a^4 + b^4 = c^4, ruled out by Fermat's n = 4 case (`fermatLastTheoremFour` in Mathlib).
H2 (open remainder): the case k ≥ 5.
Combination: split on k ≤ 4 versus k ≥ 5. -/

namespace OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R2

/-- Case k ≤ 4 (provable using FLT for exponent 4). -/
def H1 : Prop :=
  ∀ (k n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ),
    k ≤ 4 → 0 < n → 0 < m →
    (∀ i, 0 < x i) → (∀ j, 0 < y j) →
    (∀ i j, x i ≠ y j) →
    ∑ i, x i ^ k = ∑ j, y j ^ k →
    k ≤ n + m

/-- Case k ≥ 5 (open). -/
def H2 : Prop :=
  ∀ (k n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ),
    5 ≤ k → 0 < n → 0 < m →
    (∀ i, 0 < x i) → (∀ j, 0 < y j) →
    (∀ i j, x i ≠ y j) →
    ∑ i, x i ^ k = ∑ j, y j ^ k →
    k ≤ n + m

theorem main : H1 → H2 → type_of% @LanderParkinSelfridge.lander_parkin_selfridge := by
  intro h1 h2 k n m x y hn hm hx hy hxy hs
  rcases le_or_gt k 4 with hk | hk
  · exact h1 k n m x y hk hn hm hx hy hxy hs
  · exact h2 k n m x y (by omega) hn hm hx hy hxy hs

end OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R2
