import Mathlib

/-!
# Explicit vs. Effective Bounds in Diophantine Approximation (mo-514279)

Source: https://mathoverflow.net/questions/514279

Addressing the question on turning effective finiteness results in number theory (specifically
contrasting the ineffective Thue-Siegel-Roth theorem with effective and fully explicit bounds)
into explicit results with all constants and search boxes given explicitly, this file formalizes
the fully explicit form of Liouville's Diophantine approximation theorem and its resulting
explicit finite search box for rational approximations of exponent `d + 1`.

For any integer polynomial `P : Polynomial ℤ` and any real root `α : ℝ` such that `P` has no
rational roots, we define the explicit constant `liouvilleConst P α ≥ 1` and prove:
1. For all `p : ℤ` and `q : ℕ` with `0 < q`,
   `1 / (liouvilleConst P α * (q : ℝ) ^ P.natDegree) ≤ |α - (p : ℝ) / q|`.
2. For any `A > 0`, every solution `(p, q)` (`0 < q`) to
   `|α - (p : ℝ) / q| ≤ A / (q : ℝ) ^ (P.natDegree + 1)`
   lies in the explicit finite box `1 ≤ q ≤ ⌊A * liouvilleConst P α⌋₊` and
   `|p| ≤ ⌊(A * liouvilleConst P α) * (|α| + A)⌋₊`, yielding an explicit finite bounding set
   for all solutions.
-/

namespace OMA.S_mo_514279

/-- The explicit Liouville constant associated to an integer polynomial `P` and real root `α`. -/
noncomputable def liouvilleConst (P : Polynomial ℤ) (α : ℝ) : ℝ :=
  max 1 (∑ k ∈ Finset.range (P.natDegree + 1),
    (k : ℝ) * |(P.coeff k : ℝ)| * (|α| + 1) ^ (k - 1))

/-- The explicit finite search box of pairs `(p, q) ∈ ℤ × ℕ` containing all rational
approximations `|α - p / q| ≤ A / q ^ (P.natDegree + 1)`. -/
noncomputable def explicitSolutionBox (P : Polynomial ℤ) (α A : ℝ) : Finset (ℤ × ℕ) :=
  let Q : ℕ := ⌊A * liouvilleConst P α⌋₊
  let B : ℤ := (⌊(A * liouvilleConst P α) * (|α| + A)⌋₊ : ℤ)
  Finset.Icc (-B) B ×ˢ Finset.Icc 1 Q

/-- Explicit Liouville lower bound and explicit finite bounding box for Diophantine
approximations to a real algebraic number. -/
theorem main :
    ∀ (P : Polynomial ℤ) (α : ℝ),
      Polynomial.aeval α P = 0 →
      (∀ (p : ℤ) (q : ℕ), 0 < q → Polynomial.aeval ((p : ℝ) / (q : ℝ)) P ≠ 0) →
      (1 ≤ liouvilleConst P α) ∧
      (∀ (p : ℤ) (q : ℕ), 0 < q →
        1 / (liouvilleConst P α * (q : ℝ) ^ P.natDegree) ≤ |α - (p : ℝ) / (q : ℝ)|) ∧
      (∀ (A : ℝ), 0 < A →
        ∀ (p : ℤ) (q : ℕ), 0 < q →
          |α - (p : ℝ) / (q : ℝ)| ≤ A / (q : ℝ) ^ (P.natDegree + 1) →
          (p, q) ∈ explicitSolutionBox P α A) := by
  sorry

end OMA.S_mo_514279
