import Mathlib

/-!
# Classification of the admissible weights of affine sl_2

Source: https://mathoverflow.net/questions/431386
Credit: @Kay0k1

The post asks for sources on admissible representations of affine Lie algebras, their basic
properties and their classification. A list of sources is not a formal statement. What is stated
here is the classification for the smallest case, affine sl_2: the definition of an admissible
weight of Kac and Wakimoto is written out on the real coroots, and main determines all admissible
weights, counts them at each level, and recovers the integrable weights at levels 0, 1, 2, ...
-/

namespace OMA.S_mo_431386

/-- The real coroots of affine sl_2. The pair `(a, n)` stands for `a • α + n • K`, where `α` is the
coroot of sl_2 and `K` is the central element, so `a` is `1` or `-1`. -/
def realCoroots : Set (ℤ × ℤ) := {β | β.1 = 1 ∨ β.1 = -1}

/-- The positive real coroots: `n > 0`, or `n = 0` and `a = 1`. -/
def positiveRealCoroots : Set (ℤ × ℤ) :=
  {β | β ∈ realCoroots ∧ (0 < β.2 ∨ (β.2 = 0 ∧ β.1 = 1))}

/-- The value of `lam + rho` on a coroot, where `lam` takes the value `j` on `α` and `k` (the
level) on `K`, and `rho` takes the values `1` and `2` (the dual Coxeter number). -/
def shifted (j k : ℂ) (β : ℤ × ℤ) : ℂ := β.1 * (j + 1) + β.2 * (k + 2)

/-- The real coroots on which the weight is integral. -/
def integralCoroots (j k : ℂ) : Set (ℤ × ℤ) :=
  {β | β ∈ realCoroots ∧ ∃ m : ℤ, shifted j k β = m}

/-- The rational span of a set of coroots. -/
def ratSpan (S : Set (ℤ × ℤ)) : Submodule ℚ (ℚ × ℚ) :=
  Submodule.span ℚ ((fun β : ℤ × ℤ => ((β.1 : ℚ), (β.2 : ℚ))) '' S)

/-- Admissible weights in the sense of Kac and Wakimoto: `lam + rho` does not take a value in
`0, -1, -2, ...` on a positive real coroot, and the integral real coroots span the same rational
space as all real coroots. -/
def Admissible (j k : ℂ) : Prop :=
  (∀ β ∈ positiveRealCoroots, ∀ m : ℕ, shifted j k β ≠ -(m : ℂ)) ∧
    ratSpan (integralCoroots j k) = ratSpan realCoroots

theorem main :
    -- the classification
    (∀ j k : ℂ, Admissible j k ↔
      ∃ p q r s : ℕ, 2 ≤ p ∧ 1 ≤ q ∧ Nat.Coprime p q ∧ 1 ≤ r ∧ r < p ∧ s < q ∧
        k + 2 = (p : ℂ) / q ∧ j + 1 = (r : ℂ) - s * ((p : ℂ) / q)) ∧
    -- the number of admissible weights at an admissible level
    (∀ p q : ℕ, 2 ≤ p → 1 ≤ q → Nat.Coprime p q →
      {j : ℂ | Admissible j ((p : ℂ) / q - 2)}.ncard = (p - 1) * q) ∧
    -- at the levels 0, 1, 2, ... these are the integrable weights
    (∀ (k : ℕ) (j : ℂ), Admissible j k ↔ ∃ m : ℕ, m ≤ k ∧ j = m) := by
  sorry

end OMA.S_mo_431386
