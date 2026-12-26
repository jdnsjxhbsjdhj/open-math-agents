import Mathlib

/-!
# Intermediate stages between lifeless and living configurations

Source: https://mathoverflow.net/questions/261993

The question asks for intermediate constructions i_1, ..., i_n between lifeless configurations A and configurations with
life L such that the step by step process has a clearly higher probability than a direct transformation, and suggests that
intermediate stages should be robust in the sense of longevity (staying in the same or a higher stage).
`main` turns this into a definition and proves that it works, for random dynamics on a finite set of configurations given
by a stochastic matrix (for example a probabilistic cellular automaton on a finite grid).
(1) `IsLadder`: decreasing sets S 0, ..., S n of configurations such that from S k the next stage S (k+1) is entered with
probability at least p in one step, and S k is kept with probability at least 1 - e. Then after n m steps the set S n is
reached with probability at least (1 - (1 - p)^m)^n - n m e.
(2) If L is entered in one step from outside L with probability at most q, then after T steps the probability is at most
T q, so a direct transformation is unlikely before time 1/q.
(3) The gap is real. Let n parts be needed, each supplied by the environment independently with probability p at each
step. If incomplete configurations are kept, life arises with probability at least 1 - d, and if they are not kept (all
parts have to appear at once) with probability at most d, for the same n, p and time T. This holds for all n > 1 and d > 0
with suitable p and T.
Self-reproduction and universal Turing machines are not modelled: L is an arbitrary set in (1) and (2).
-/

namespace OMA.S_mo_261993

/-- `P x y` is the probability to pass from `x` to `y` in one step. -/
def IsStochastic {Ω : Type} [Fintype Ω] (P : Matrix Ω Ω ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1

/-- The probability to be in `L` after `T` steps, starting from `A`. -/
noncomputable def reach {Ω : Type} [Fintype Ω] [DecidableEq Ω] (P : Matrix Ω Ω ℝ) (T : ℕ) (A : Ω) (L : Finset Ω) : ℝ :=
  ∑ y ∈ L, (P ^ T) A y

/-- Robust intermediate stages `S 0 ⊇ S 1 ⊇ ... ⊇ S n`. -/
structure IsLadder {Ω : Type} [Fintype Ω] (P : Matrix Ω Ω ℝ) (n : ℕ) (S : ℕ → Finset Ω) (p e : ℝ) : Prop where
  decreasing : ∀ k < n, S (k + 1) ⊆ S k
  advance : ∀ k < n, ∀ x ∈ S k, p ≤ ∑ y ∈ S (k + 1), P x y
  longevity : ∀ k ≤ n, ∀ x ∈ S k, 1 - e ≤ ∑ y ∈ S k, P x y

/-- The random supply of parts: the set `R` of parts appears with probability `p^|R| (1-p)^(n-|R|)`. The new
configuration is `X ∪ R` if `X` is complete or if incomplete configurations are kept, and `R` otherwise. -/
noncomputable def parts (n : ℕ) (p : ℝ) (keep : Prop) [Decidable keep] : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  fun X Y => ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) *
    (if (if X = Finset.univ ∨ keep then X ∪ R else R) = Y then 1 else 0)

theorem main :
    (∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (P : Matrix Ω Ω ℝ), IsStochastic P →
      ∀ (n : ℕ) (S : ℕ → Finset Ω) (p e : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ e → IsLadder P n S p e →
        ∀ (m : ℕ), ∀ A ∈ S 0, (1 - (1 - p) ^ m) ^ n - (n * m : ℕ) * e ≤ reach P (n * m) A (S n)) ∧
    (∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (P : Matrix Ω Ω ℝ), IsStochastic P →
      ∀ (L : Finset Ω) (q : ℝ), 0 ≤ q → (∀ x ∉ L, ∑ y ∈ L, P x y ≤ q) →
        ∀ (T : ℕ), ∀ A ∉ L, reach P T A L ≤ T * q) ∧
    (∀ n : ℕ, 1 < n → ∀ d : ℝ, 0 < d → ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
      IsStochastic (parts n p True) ∧ IsStochastic (parts n p False) ∧ ∃ T : ℕ,
        1 - d ≤ reach (parts n p True) T ∅ {Finset.univ} ∧ reach (parts n p False) T ∅ {Finset.univ} ≤ d) := by
  sorry

end OMA.S_mo_261993
