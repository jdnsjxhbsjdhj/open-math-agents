import OMAStatements.S_mo_395188
import Mathlib

/-!
System and integer-exponent reduction for mo-395188

-- Credit: @bigdegenenergy

We separate the Diophantine core of `OMA.S_mo_395188.main` from two algebraic
and analytic ingredients:
- `H2` compresses any finite system of integer polynomials into a single
  polynomial via a sum of squares over `ℚ`, preserving all iterated stages.
- `H3` bridges the purely natural-number tower bound `2 ^ (d ^ n)` to the
  arbitrary real double-exponential bound `β ^ (α ^ n)`.
- `H1` is the remaining purely rational/integer-system Diophantine core.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_395188_R1
open OMA.S_mo_395188

/-- Purely rational/natural-number Diophantine core for a finite polynomial system. -/
def H1 : Prop :=
  ∃ (k m : ℕ) (M : ℤ) (Ps : Fin m → MvPolynomial (Option (Fin k)) ℤ),
    0 < k ∧
    (∀ x : ℤ, M ≤ x →
      ∃ y : Fin k → ℕ, ∀ i : Fin m, evalAt (Ps i) (x : ℚ) (fun j => (y j : ℚ)) = 0) ∧
    ∀ d : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ x ∈ (fun allowed : Set ℚ =>
        {q | (∃ z : ℤ, 0 ≤ z ∧ z ≤ max 2 M ∧ (z : ℚ) = q) ∨
          ((M : ℚ) < q ∧ ∃ y : Fin k → ℚ, (∀ j, y j ∈ allowed) ∧
            ∀ i : Fin m, evalAt (Ps i) q y = 0)})^[n + 1] Set.univ,
        (∀ z : ℤ, (z : ℚ) ≠ x) → ((2 ^ (d ^ n) : ℕ) : ℚ) ≤ x

/-- Sum-of-squares compression of a finite system of polynomials over `ℚ`. -/
def H2 : Prop :=
  ∀ {k m : ℕ} (M : ℤ) (Ps : Fin m → MvPolynomial (Option (Fin k)) ℤ),
    ∃ P : MvPolynomial (Option (Fin k)) ℤ,
      (∀ x : ℚ, ∀ y : Fin k → ℚ,
        evalAt P x y = 0 ↔ ∀ i : Fin m, evalAt (Ps i) x y = 0) ∧
      (∀ n : ℕ, stages P M n = (fun allowed : Set ℚ =>
        {q | (∃ z : ℤ, 0 ≤ z ∧ z ≤ max 2 M ∧ (z : ℚ) = q) ∨
          ((M : ℚ) < q ∧ ∃ y : Fin k → ℚ, (∀ j, y j ∈ allowed) ∧
            ∀ i : Fin m, evalAt (Ps i) q y = 0)})^[n + 1] Set.univ)

/-- Analytic bridge from `2 ^ (d ^ n)` to arbitrary real `β ^ (α ^ n)`. -/
def H3 : Prop :=
  ∀ β α : ℝ, 0 < β → 0 < α →
    ∃ d N0 : ℕ, ∀ n : ℕ, N0 ≤ n → β ^ (α ^ n) < ((2 ^ (d ^ n) : ℕ) : ℝ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_395188.main := by
  intro h1 h2 h3
  obtain ⟨k, m, M, Ps, hk, hint, hgrow⟩ := h1
  obtain ⟨P, hPiff, hPstages⟩ := h2 M Ps
  refine ⟨k, M, P, hk, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := hint x hx
    exact ⟨y, (hPiff (x : ℚ) (fun j => (y j : ℚ))).mpr hy⟩
  · intro β α hβ hα
    obtain ⟨d, N0, hN0⟩ := h3 β α hβ hα
    obtain ⟨N1, hN1⟩ := hgrow d
    refine ⟨max N0 N1, fun n hn => ?_⟩
    refine ⟨((2 ^ (d ^ n) : ℕ) : ℝ), hN0 n (le_trans (le_max_left N0 N1) hn), ?_⟩
    intro x hx hnonint
    rw [hPstages n] at hx
    have hq : ((2 ^ (d ^ n) : ℕ) : ℚ) ≤ x :=
      hN1 n (le_trans (le_max_right N0 N1) hn) x hx hnonint
    have hr : (((2 ^ (d ^ n) : ℕ) : ℚ) : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast hq
    simpa using hr

end OMA.R_mo_395188_R1
