import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Data.Fintype.Card

/-!
# Four approximate evaluations per extra bit of an isolated analytic zero

Source: https://mathoverflow.net/questions/460326
Credit: @siddsg7. Background: Ko and Friedman, Computational complexity
of real functions, Corollary 4.3.1, and the discussion of uniformity
in the source comments.

A concrete nonuniform algorithm for a fixed real zero z. Supply a
sufficiently close dyadic center and a starting precision k₀, together
with two fixed natural numbers m (multiplicity) and b. Existence of
such finite advice follows from the theorem and density of dyadics.

At radius R=2^(-k) sample the four quarter-interval centers to absolute
error at most 2^(-mk-b). Take ANY sample of smallest absolute reported
value, including ties. It is within R/2 of z, so repeat with k+1.
All points are dyadic with linearly many bits. Computing each reported
dyadic value in polynomial time thus costs polynomial time in k, and
only four calls are needed per bit. No sign change is required.

This produces approximations to a specified zero. It never infers
exact equality by rounding. The last clause shows how every fixed
precision can give identical all-zero replies on [0,1] for two
linear functions with different unique roots. The advice is local,
not a procedure to isolate every zero from just an evaluator. As
usual exclude an identically zero germ, whose zeros can be arbitrary.
-/
namespace OMA.S_mo_460326
open Filter Topology
noncomputable section
def rad (k : ℕ) : ℝ := (1/2 : ℝ)^k
def probe (c R : ℝ) (i : Fin 4) : ℝ := c + (2*(i.val : ℝ)-3)*R/4

def Claim : Prop :=
  (∀ (f : ℝ → ℝ) (z : ℝ), AnalyticAt ℝ f z → f z = 0 → (¬ ∀ᶠ x in 𝓝 z, f x = 0) →
    ∃ m b k₀ : ℕ, 0 < m ∧ ∀ k ≥ k₀, ∀ c : ℝ, |c-z| ≤ rad k →
      ∀ v : Fin 4 → ℝ, (∀ i, |v i - f (probe c (rad k) i)| ≤ rad (m*k+b)) →
      (∃ j, ∀ i, |v j| ≤ |v i|) ∧
      ∀ j, (∀ i, |v j| ≤ |v i|) → |probe c (rad k) j - z| ≤ rad (k+1)) ∧
  (∀ b : ℕ, ∃ f g : ℝ → ℝ,
    (∀ x, AnalyticAt ℝ f x ∧ AnalyticAt ℝ g x) ∧
    (∀ x, f x = 0 ↔ x = 0) ∧ (∀ x, g x = 0 ↔ x = 1) ∧
    ∀ x ∈ Set.Icc (0:ℝ) 1, |f x| ≤ rad b ∧ |g x| ≤ rad b)
end
theorem main : Claim := by
  sorry
end OMA.S_mo_460326
