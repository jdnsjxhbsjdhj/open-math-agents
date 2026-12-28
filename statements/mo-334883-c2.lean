-- corrects: mo-334883
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi

/-!
# Weighted unrestricted Golomb rulers

Source: https://mathoverflow.net/questions/334883
Placement definitions from the first edition by @romechenko.
This edition gives a finite moment formula for the optimum and a polynomial cutoff.
As before, d is a lower bound on the number of outputs and length means span.

The weights are −1, 1^ℓ, …, t^ℓ. Consecutive positions in a placement must
use different mark indices. The span is the length of the smallest integer
interval containing the marks. The optimization asks for at least d distinct
sums and requires every admissible placement to give a different sum.
-/

namespace OMA.S_mo_334883_c2

abbrev Placement (t m : ℕ) :=
  {f : Fin (t + 1) → Fin m //
    ∀ i j : Fin (t + 1), j.val = i.val + 1 → f i ≠ f j}

def weight (t ℓ : ℕ) (i : Fin (t + 1)) : ℤ :=
  if i.val = 0 then -1 else (i.val : ℤ) ^ ℓ

/-- The total weight assigned to each mark by a placement. -/
def profile {t m : ℕ} (ℓ : ℕ) (f : Placement t m) (j : Fin m) : ℤ :=
  ∑ i : Fin (t + 1), if f.val i = j then weight t ℓ i else 0

def weightedSum {t m : ℕ} (ℓ : ℕ) (a : Fin m → ℤ) (f : Placement t m) : ℤ :=
  ∑ i : Fin (t + 1), weight t ℓ i * a (f.val i)

def IsRuler {t m : ℕ} (ℓ : ℕ) (a : Fin m → ℤ) : Prop :=
  Monotone a ∧ Function.Injective (weightedSum (t := t) ℓ a)

def placementCount (t m : ℕ) : ℕ :=
  m * (m - 1) ^ t

def LeastMarkCount (t d m : ℕ) : Prop :=
  0 < m ∧ d ≤ placementCount t m ∧
    ∀ q : ℕ, 0 < q → d ≤ placementCount t q → m ≤ q

/-- By translating the marks, a ruler of span at most s can be put in [0,s]. -/
def HasRulerInSpan (t ℓ m s : ℕ) : Prop :=
  ∃ a : Fin m → Fin (s + 1),
    IsRuler (t := t) ℓ (fun i => (a i).val)

open MvPolynomial

noncomputable def form {t m : ℕ} (ℓ : ℕ) (f : Placement t m) :
    MvPolynomial (Fin m) ℤ :=
  ∑ j, C (profile ℓ f j) * X j

/-- A square ensures that summing over an integer box cannot cancel witnesses. -/
noncomputable def discriminant (t ℓ m : ℕ) : MvPolynomial (Fin m) ℤ :=
  (∏ f : Placement t m, ∏ g : Placement t m,
    if f = g then 1 else form ℓ f - form ℓ g) ^ 2

/-- Uses only the coefficients and univariate power sums, including exponent zero. -/
noncomputable def moment {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (s : ℕ) : ℤ :=
  ∑ e ∈ P.support, P.coeff e * ∏ i : Fin m, ∑ x : Fin (s + 1), (x.val : ℤ) ^ e i

def cutoff (t m : ℕ) := (t + 1) * m ^ t * placementCount t m

noncomputable def answer (t ℓ m : ℕ) :=
  ∑ s ∈ Finset.range (cutoff t m), if moment (discriminant t ℓ m) s = 0 then 1 else (0 : ℕ)

def Exact (ℓ m s : ℕ) : Prop :=
  HasRulerInSpan 2 ℓ m s ∧ ∀ r, HasRulerInSpan 2 ℓ m r → s ≤ r

/-- The general formula, feasibility and optimality over all eligible mark counts.
The last clauses give bounds and closed evaluations for the three weights. -/
theorem main :
    (∀ t ℓ d : ℕ, 0 < ℓ →
      (∀ q : ℕ, Nat.card (Placement t q) = placementCount t q) ∧
      ∃ m : ℕ, LeastMarkCount t d m ∧
        ((∃ (q : ℕ) (a : Fin q → ℤ),
            0 < q ∧ d ≤ placementCount t q ∧ IsRuler (t := t) ℓ a) ↔
          Function.Injective (profile (t := t) (m := m) ℓ)) ∧
        (Function.Injective (profile (t := t) (m := m) ℓ) →
          answer t ℓ m ≤ cutoff t m ∧ HasRulerInSpan t ℓ m (answer t ℓ m) ∧
            ∀ q s : ℕ, 0 < q → d ≤ placementCount t q →
              HasRulerInSpan t ℓ q s → answer t ℓ m ≤ s)) ∧
    (∀ ℓ m : ℕ, 0 < ℓ → 2 ≤ m →
      ((∃ s, HasRulerInSpan 2 ℓ m s) ↔ 2 ≤ ℓ)) ∧
    (∀ ℓ m s : ℕ, HasRulerInSpan 2 ℓ m s →
      m * (m - 1) ≤ 2 * s ∧ placementCount 2 m ≤ (2 ^ ℓ + 2) * s + 1) ∧
    (∀ ℓ m s : ℕ, 2 * s < 2 ^ ℓ →
      (HasRulerInSpan 2 ℓ m s ↔ HasRulerInSpan 1 1 m s)) ∧
    (∀ ℓ : ℕ, 2 ≤ ℓ → Exact ℓ 2 1 ∧
      Exact ℓ 3 (if ℓ = 2 then 5 else 3) ∧
      Exact ℓ 4 (if ℓ = 2 then 16 else if ℓ = 3 then 9 else 6)) := by
  sorry

end OMA.S_mo_334883_c2
