import Mathlib

/-!
# Straight-line program lower bounds for factorial and Pochhammer polynomials in the BSS model

Source: https://mathoverflow.net/questions/212718
Credit: @Kay0k1

In the Shub-Smale / BSS model over Z, the tau-complexity tau(n!) is the minimum length L of a
ring straight-line program (SLP) using constants {0, 1} and operations {+, -, *} that computes
n!. By Shub-Smale, if tau(n!) is not polylog(n), then P != NP in the BSS model.
We formalize the exact SLP framework over Z and Z[X] and prove:
1. Double-exponential value bound: every wire k <= L of a Z-SLP starting from {0, 1} evaluates
   to an integer v_k with |v_k| <= 2^(2^k).
2. Unconditional factorial lower bound: for every n >= 4, we have 2^n <= n!, so every Z-SLP
   of length L computing n! must satisfy n <= 2^L (i.e. L >= log_2(n)).
3. Degree bound for univariate polynomial SLPs: every wire k <= L of a Z[X]-SLP starting
   from {0, 1, X} evaluates to a polynomial P_k with P_k.natDegree <= 2^k.
4. Root-counting lower bound: every Z[X]-SLP of length L computing a nonzero polynomial
   vanishing on {1, ..., n} (such as the Pochhammer product prod_{j=1}^n (X - j)) must satisfy
   n <= 2^L.
5. Explicit constructive upper bound: for every n : ℕ, there is a valid Z-SLP of length
   3 * n + 1 computing n!.

Scope: proves the exact double-exponential value bound, unconditional Omega(log n) lower bounds
for both n! and the falling factorial polynomial in the integer ring SLP (tau-complexity)
model, and an explicit O(n) upper bound. Does not resolve the open Shub-Smale tau-conjecture
or P vs NP in the BSS model.
-/

namespace OMA.S_mo_212718

inductive IntOp where
  | const0
  | const1
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)

def IntOp.eval (prev : ℕ → ℤ) : IntOp → ℤ
  | .const0 => 0
  | .const1 => 1
  | .add i j => prev i + prev j
  | .sub i j => prev i - prev j
  | .mul i j => prev i * prev j

def IntOp.ValidAt (k : ℕ) : IntOp → Prop
  | .const0 => True
  | .const1 => True
  | .add i j => i ≤ k ∧ j ≤ k
  | .sub i j => i ≤ k ∧ j ≤ k
  | .mul i j => i ≤ k ∧ j ≤ k

def evalSLPTable (ops : ℕ → IntOp) : ℕ → ℕ → ℤ
  | 0 => fun _ => 0
  | k + 1 =>
    let prev := evalSLPTable ops k
    fun j => if j = k + 1 then (ops k).eval prev else prev j

def evalSLP (ops : ℕ → IntOp) (k : ℕ) : ℤ :=
  evalSLPTable ops k k

def ValidSLP (ops : ℕ → IntOp) (L : ℕ) : Prop :=
  ∀ k : ℕ, k < L → (ops k).ValidAt k

inductive PolyOp where
  | const0
  | const1
  | varX
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)

noncomputable def PolyOp.eval (prev : ℕ → Polynomial ℤ) : PolyOp → Polynomial ℤ
  | .const0 => 0
  | .const1 => 1
  | .varX => Polynomial.X
  | .add i j => prev i + prev j
  | .sub i j => prev i - prev j
  | .mul i j => prev i * prev j

def PolyOp.ValidAt (k : ℕ) : PolyOp → Prop
  | .const0 => True
  | .const1 => True
  | .varX => True
  | .add i j => i ≤ k ∧ j ≤ k
  | .sub i j => i ≤ k ∧ j ≤ k
  | .mul i j => i ≤ k ∧ j ≤ k

noncomputable def evalPolySLPTable (ops : ℕ → PolyOp) : ℕ → ℕ → Polynomial ℤ
  | 0 => fun _ => 0
  | k + 1 =>
    let prev := evalPolySLPTable ops k
    fun j => if j = k + 1 then (ops k).eval prev else prev j

noncomputable def evalPolySLP (ops : ℕ → PolyOp) (k : ℕ) : Polynomial ℤ :=
  evalPolySLPTable ops k k

def ValidPolySLP (ops : ℕ → PolyOp) (L : ℕ) : Prop :=
  ∀ k : ℕ, k < L → (ops k).ValidAt k

theorem main :
    -- (1) Double-exponential value bound for any valid integer SLP
    (∀ (ops : ℕ → IntOp) (L : ℕ), ValidSLP ops L →
      ∀ k : ℕ, k ≤ L → |evalSLP ops k| ≤ (2 : ℤ) ^ (2 ^ k)) ∧
    -- (2) Unconditional Omega(log n) lower bound for computing n! (n >= 4)
    (∀ (n L : ℕ) (ops : ℕ → IntOp),
      4 ≤ n → ValidSLP ops L → evalSLP ops L = (Nat.factorial n : ℤ) → n ≤ 2 ^ L) ∧
    -- (3) Degree bound for any valid univariate polynomial SLP over Z
    (∀ (ops : ℕ → PolyOp) (L : ℕ), ValidPolySLP ops L →
      ∀ k : ℕ, k ≤ L → (evalPolySLP ops k).natDegree ≤ 2 ^ k) ∧
    -- (4) Root-counting lower bound: any nonzero polynomial SLP vanishing on {1, ..., n}
    (∀ (n L : ℕ) (ops : ℕ → PolyOp),
      ValidPolySLP ops L →
      evalPolySLP ops L ≠ 0 →
      (∀ j : ℕ, 1 ≤ j → j ≤ n → (evalPolySLP ops L).eval (j : ℤ) = 0) →
      n ≤ 2 ^ L) ∧
    -- (5) Constructive O(n) upper bound: there exists a valid Z-SLP of length 2*n + 1 computing n!
    (∀ n : ℕ, ∃ ops : ℕ → IntOp, ValidSLP ops (2 * n + 1) ∧
      evalSLP ops (2 * n + 1) = (Nat.factorial n : ℤ)) := by
  sorry

end OMA.S_mo_212718
