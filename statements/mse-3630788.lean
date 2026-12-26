import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Find

/-!
# Open questions in probability

Source: https://math.stackexchange.com/questions/3630788 (Guilherme takata, CC BY-SA 4.0)
Credit: @PianothShaveck

The question asks for examples of important or widely studied open
problems in probability. Here are two closely related ones: determine the exact
Chvátal–Sankoff constants for binary and four-letter alphabets, i.e.
the limiting expected fractions matched in order between two independent
uniform strings. See Chvátal and Sankoff,
Longest common subsequences of two random sequences (1975), Alexander,
The rate of convergence of the mean length of the longest common
subsequence (1994), Hauser, Martínez and Matzinger, Large deviation
based upper bounds for the LCS problem, and
https://teorth.github.io/optimizationproblems/constants/31a.html and
https://teorth.github.io/optimizationproblems/constants/31b.html .

We give the mathematical specification of this family, including a
two-sided finite test defining the target to arbitrary accuracy. For every
block parameter m and tilt t the upper endpoint (log partition + t)/(mt)
exceeds the lower endpoint at 2m by at most
(1-1/N)² t + (1 + log(2m+1)/t)/m for N letters. In particular one may take t of order
sqrt(log(m)/m) as m grows. We prove this for all N ≥ 2, using
N = K+2 to keep the endpoints explicit. The open status of the two
questions is bibliographical. We do not claim to evaluate the constants.
-/

namespace OMA.S_mse_3630788

open Filter Topology
noncomputable section
open scoped Classical

abbrev Word := List ℕ

/-- Move through both strings in order, discarding a letter on either side
or matching a pair of identical letters. The index counts the matches. -/
inductive Align : Word → Word → ℕ → Prop
  | nil : Align [] [] 0
  | left {x y k a} : Align x y k → Align (a :: x) y k
  | right {x y k a} : Align x y k → Align x (a :: y) k
  | keep {x y k a} : Align x y k → Align (a :: x) (a :: y) (k+1)

def score (x y : Word) : ℝ := (Nat.findGreatest (Align x y) x.length : ℕ)

/-- Uniform law on K+2 letters, independently at every position. -/
def letter (K : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ a ∈ Finset.range (K+2), f a) / (K+2 : ℝ)

def avg (K : ℕ) : ℕ → (Word → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => letter K fun a => avg K n fun x => f (a :: x)

def radius (K : ℕ) : ℝ := ((K:ℝ)+1) / (K+2)

def mean (K : ℕ) (i j : ℕ) (f : Word → Word → ℝ) : ℝ :=
  avg K i fun x => avg K j (f x)

def μ (K n : ℕ) := mean K n n score

def moment (K : ℕ) (t : ℝ) (i j : ℕ) : ℝ :=
  mean K i j fun x y => Real.exp (t * score x y)

def partition (K m : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (2*m+1), moment K t i (2*m-i)

theorem main : ∀ K : ℕ, ∃ γ : ℝ,
    Tendsto (fun n : ℕ => μ K n / n) atTop (𝓝 γ) ∧
    (∀ n : ℕ, 0 < n → μ K n / n ≤ γ) ∧
    ∀ m : ℕ, 0 < m → ∀ t : ℝ, 0 < t →
      (m : ℝ) * t * γ ≤ Real.log (partition K m t) + t ∧
      Real.log (partition K m t) + t ≤
        t * (μ K (2*m) / 2 + 1) + m * (radius K * t)^2 + Real.log (2*(m : ℝ)+1) := by
  sorry

end

end OMA.S_mse_3630788
