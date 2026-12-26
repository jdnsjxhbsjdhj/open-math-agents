import Mathlib

/-!
Source: https://mathoverflow.net/questions/392894
Credit: @Kay0k1

Discrete coarse geometry comparison of finite-propagation kernel operators
on N under the linear metric d1(i, j) = |i - j| and the quadratic metric
d2(i, j) = |i^2 - j^2|. Proves the right shift operator has finite propagation
for d1 but not for d2, separating the two metrics coarsely.
-/

namespace OMA.S_mo_392894

def HasFinitePropagation (d : ℕ → ℕ → ℕ) (T : ℕ → ℕ → ℂ) : Prop :=
  ∃ R : ℕ, ∀ i j : ℕ, d i j > R → T i j = 0

def d1 (i j : ℕ) : ℕ := Int.natAbs ((i : ℤ) - (j : ℤ))

def d2 (i j : ℕ) : ℕ := Int.natAbs ((i : ℤ) ^ 2 - (j : ℤ) ^ 2)

def shiftOp (i j : ℕ) : ℂ := if j = i + 1 then 1 else 0

theorem main :
  HasFinitePropagation d1 shiftOp ∧ ¬ HasFinitePropagation d2 shiftOp := by
  sorry

end OMA.S_mo_392894
