import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Open questions in algebraic geometry that need insights from computations

Source: https://math.stackexchange.com/questions/3880570 (Conjecture, CC BY-SA 4.0)
Credit: @PianothShaveck

The question requests examples where more data would help. We give a
finite-data method for the point-counting problems in Ivan Pogildiakov,
https://arxiv.org/abs/1703.08312 Questions 1.1 and 1.2, in the
hyperelliptic setting, and their refinement by rational splitting pattern.
For a given odd q, which genera admit a pointless hyperelliptic curve?
From what genus on are there examples in every genus? More generally,
which individual fibers over rational x can split with no rational branch
point? The literature status concerns these classification questions,
not whether a bound alone exists. See also Becker and Glass,
https://arxiv.org/abs/1209.2984 . We do not claim a sharp genus bound.

Use the standard equation model of genus g ≥ 2 in odd characteristic,
y² = c f(x), f monic squarefree of degree 2g+2, c a nonsquare. The
infinity fiber has equation y² = c. In the pointless case no rational
point of the base can be branched or split. The theorem concerns the
equations and their rational fibers. We count equations, not isomorphism
classes. The algebro-geometric interpretation uses the usual two charts
(see Pogildiakov, p. 5), not a new curve classification theorem.

For each pattern only two tables U and N up to degree q are needed.
They count polynomials by their values, with no factorization or
smoothness test. Continue both geometrically and recover S successively
by the triangular identity. This gives exact existence tests, and an
explicit cutoff for the all-genera question, even with prescribed fibers.
-/

namespace OMA.S_mse_3880570

open Polynomial Finset
noncomputable section

variable {K : Type} [Field K]

def Family (d : ℕ) (P : K[X] → Prop) :=
  {f : K[X] // f.Monic ∧ f.natDegree = d ∧ P f}

def Profile (c : K) (s : Set K) (f : K[X]) : Prop :=
  ∀ x : K, f.eval x ≠ 0 ∧ ((∃ y : K, y ^ 2 = c * f.eval x) ↔ x ∈ s)

def U (K : Type) [Field K] (d : ℕ) :=
  Nat.card (Family d (fun f : K[X] => ∀ x, f.eval x ≠ 0))

def N (c : K) (s : Set K) (d : ℕ) :=
  Nat.card (Family d (Profile c s))

def S (c : K) (s : Set K) (d : ℕ) :=
  Nat.card (Family d (fun f => Profile c s f ∧ Squarefree f))

def PointlessModel (c : K) (g : ℕ) : Prop :=
  ∃ f : K[X], f.Monic ∧ f.natDegree = 2*g + 2 ∧ Squarefree f ∧
    (∀ x y : K, y ^ 2 ≠ c * f.eval x) ∧ (∀ y : K, y ^ 2 ≠ c)

theorem main :
    ∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) →
    ∀ c : K, (∀ y : K, y ^ 2 ≠ c) →
    (∀ s : Set K,
      (∀ d, Fintype.card K ≤ d →
        U K (d+1) = Fintype.card K * U K d ∧
        N c s (d+1) = Fintype.card K * N c s d) ∧
      (∀ d, S c s d + ∑ j ∈ range (d / 2),
        U K (j+1) * S c s (d - 2*(j+1)) = N c s d) ∧
      (∀ d, 0 < S c s d ↔ ∃ f : K[X], f.Monic ∧ f.natDegree = d ∧
        Profile c s f ∧ Squarefree f) ∧
      (∀ d, 3 * Fintype.card K ≤ d → 0 < S c s d)) ∧
    (∀ g, 2 ≤ g → (PointlessModel c g ↔ 0 < S c ∅ (2*g + 2))) ∧
    (∀ b, 2 ≤ b → ((∀ g, b ≤ g → PointlessModel c g) ↔
      ∀ g, b ≤ g → 2*g + 2 < 3 * Fintype.card K → 0 < S c ∅ (2*g + 2))) := by
  sorry

end
end OMA.S_mse_3880570
