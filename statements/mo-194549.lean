import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Renewal shot noise with dependent waiting times and marks

Source: DemiMath, https://mathoverflow.net/questions/194549
Credit: @siddsg7

The given hypotheses alone do not force convergence of the variance
or a limit in law, even after centering. Here is a counterexample with
a continuous positive kernel and bounded i.i.d. pairs. We also give a
variance asymptotic for this pair law for any decaying kernel.

At each renewal take a fresh pair (τ,ξ) with law
(1,1), (1,−1), (2,0) of probabilities 1/4, 1/4, 1/2 respectively.
The components are dependent since |ξ| = 2 − τ. Write t = n+r with
0 < r ≤ 1, so that the strict cutoff in the question includes exactly
the renewal epochs ≤ n. Set g j = f(j+r). Each letter is uniform among four choices, the last two giving (2,0).
The finite expectation E
below is defined by conditioning on the first pair. Its argument x
is the accumulated sum. A one-step wait contributes ±g(n−1) and leaves
n−1 steps. A two-step wait contributes zero and leaves max(n−2,0)
steps. The remaining pairs always have the same independent product law.

At every fixed phase, Var M(n+r) = (Σ_{j<n} f(j+r)²)/3 + o(1).
In particular the variance has a finite phase limit whenever these
squares are summable. In that case we also prove convergence of expectations
at fixed phase for every test with uniformly quadratic second differences.
For the explicit kernel below, exactly u^(-3/4)
for u ≥ 1, the phases 1/4 and 3/4 give different limits. A bounded
continuous test separates the same phases, ruling out weak convergence
without relying on moment convergence. Any full-time limit would be
common to all phases.
-/
namespace OMA.S_mo_194549

open Finset Filter Topology
noncomputable section


abbrev Path := ℕ → Fin 4

def wait (i : Fin 4) : ℕ := if i.val < 2 then 1 else 2

def reward (i : Fin 4) : ℝ := if i.val = 0 then 1 else if i.val = 1 then -1 else 0

def prepend (i : Fin 4) (w : Path) : Path
  | 0 => i
  | j+1 => w j

/-- Uniform average over all words of length n. The tail is unused. -/
def uniform : ℕ → (Path → ℝ) → ℝ
  | 0, h => h (fun _ => 0)
  | n+1, h =>
      (uniform n (fun w => h (prepend 0 w)) + uniform n (fun w => h (prepend 1 w)) +
       uniform n (fun w => h (prepend 2 w)) + uniform n (fun w => h (prepend 3 w))) / 4

/-- Epoch of the (j+1)-st renewal. -/
def epoch (w : Path) (j : ℕ) := ∑ i ∈ range (j+1), wait (w i)

/-- The sum of marked shots up to the strict cutoff t = n+r, with g j = f(j+r). -/
def shot (g : ℕ → ℝ) (n : ℕ) (w : Path) :=
  ∑ j ∈ range n, if epoch w j ≤ n then reward (w j) * g (n - epoch w j) else 0

def E (g : ℕ → ℝ) (test : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => test x
  | 1, x => (test (x + g 0) + test (x - g 0) + 2 * test x) / 4
  | n+2, x => (E g test (n+1) (x + g (n+1)) + E g test (n+1) (x - g (n+1)) +
      2 * E g test n x) / 4

def variance (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  E g (fun x => (x - E g id n 0)^2) n 0

def energy (g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, (g j)^2

def base (u : ℝ) := (max u 1) ^ (-(3/4 : ℝ))

def B : ℝ := 1 + ∑' j : ℕ, base (j + 3/4)^2

def kernel (u : ℝ) := base u + 8 * B * max (1 - 2 * |u|) 0

def samples (r : ℝ) (j : ℕ) := kernel (j + r)

def cut (x : ℝ) := min (16*B^2) (x^2)

def CommonLimit (a : ℝ → ℕ → ℝ) : Prop :=
  ∃ L : ℝ, ∀ r ∈ Set.Ioc (0 : ℝ) 1, Tendsto (a r) atTop (𝓝 L)

def ExactLaw : Prop :=
  ∀ (g : ℕ → ℝ) (test : ℝ → ℝ) (n : ℕ),
    uniform n (fun w => test (shot g n w)) = E g test n 0

def LimitTest : Prop :=
  ∀ (g : ℕ → ℝ), Summable (fun j => g j ^ 2) →
    ∀ (test : ℝ → ℝ) (C : ℝ), 0 ≤ C →
      (∀ x u, |test (x+u) + test (x-u) - 2*test x| ≤ C*u^2) →
      ∃ L, Tendsto (fun n => E g test n 0) atTop (𝓝 L)

def Claim : Prop :=
  ExactLaw ∧ LimitTest ∧
  (∀ (g : ℕ → ℝ) (n : ℕ), E g id n 0 = 0) ∧
  (∀ g : ℕ → ℝ, Tendsto g atTop (𝓝 0) →
    Tendsto (fun n => variance g n - energy g n / 3) atTop (𝓝 0)) ∧
  Continuous kernel ∧ (∀ u, 0 < kernel u) ∧
  (∀ u : ℝ, 1 ≤ u → kernel u = u ^ (-(3/4 : ℝ))) ∧
  (∀ r ∈ Set.Ioc (0 : ℝ) 1, Summable (fun j => samples r j ^ 2) ∧
    Tendsto (variance (samples r)) atTop (𝓝 ((∑' j, samples r j ^ 2) / 3))) ∧
  ¬ CommonLimit (fun r => variance (samples r)) ∧
  Continuous cut ∧ (∀ x, 0 ≤ cut x ∧ cut x ≤ 16*B^2) ∧
  ¬ CommonLimit (fun r n => E (samples r) cut n 0)

theorem main : Claim := by
  sorry

end
end OMA.S_mo_194549
