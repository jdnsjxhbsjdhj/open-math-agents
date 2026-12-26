import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Int.Interval

/-!
# An open problem in one complex variable

Source: https://math.stackexchange.com/questions/3611711 (Brandon Battye, CC BY-SA 4.0)
Credit: @PianothShaveck

The question requests a research problem. I suggest determining Landau's
constant: how large a disk is guaranteed in the image of the open unit
disk under an arbitrary holomorphic function with derivative 1 at 0?
No injectivity is required. Is Rademacher's proposed value
Γ(1/3) Γ(5/6) / Γ(1/6) exact? See
https://teorth.github.io/optimizationproblems/constants/57b.html .

Here is a concrete starting point using just one complex variable and
finite geometry. Can one beat that number by a polynomial? We prove that
the strict upper bounds on the constant are exactly the thresholds
beaten by the finite tests below. They use Gaussian rationals, a disk
mesh and a finite set of holes. Distances in each test can be checked
by squaring. Thus even a tiny strict improvement admits a finite witness.
We do not claim a numerical improvement or a resolution of the conjecture.

Related work: Rademacher, On the Bloch-Landau constant (1943).
Computability, including the use of covering grids, is due to Robert
Rettinger, On computable approximations of Landau's constant (LMCS).
-/

namespace OMA.S_mse_3611711
open Metric

/-- All radii strictly below R are guaranteed. -/
def guaranteed (R : ℝ) : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
    ∀ r : ℝ, 0 < r → r < R → ∃ w : ℂ, ball w r ⊆ f '' ball 0 1

abbrev Pair := ℚ × ℚ

noncomputable def pt (a : Pair) : ℂ := a.1 + (a.2 : ℂ) * Complex.I

noncomputable def poly (n : ℕ) (a : Fin n → Pair) (z : ℂ) : ℂ :=
  z + ∑ j : Fin n, pt (a j) * z^(j.val+2)

noncomputable def bound (n : ℕ) (a : Fin n → Pair) : ℝ :=
  1 + ∑ j : Fin n, (|((a j).1 : ℝ)| + |((a j).2 : ℝ)|) * ((j.val:ℝ)+2)

noncomputable def mesh (k : ℕ) : Finset ℂ := by
  classical
  let s := Finset.Icc (-(k : ℤ)) (k : ℤ)
  exact ((s ×ˢ s).image (fun u => ((u.1 : ℂ) + (u.2 : ℂ) * Complex.I) / k)).filter
    (fun z => ‖z‖ ≤ 1)

/-- Only coefficients indexed by j < n are read. Each mesh image must
be far enough from every hole but within the test radius of some hole. -/
def certificate (R : ℝ) : Prop :=
  ∃ (s : ℚ) (n k : ℕ) (a : Fin n → Pair) (H : Finset Pair),
    0 < s ∧ (s : ℝ) < R ∧ 0 < k ∧
    ∀ z ∈ mesh k,
      (∀ w ∈ H, bound n a * (2 / (k:ℝ)) < dist (poly n a z) (pt w)) ∧
      ∃ w ∈ H, dist (poly n a z) (pt w) + bound n a * (2 / (k:ℝ)) < (s:ℝ)

theorem main : ∀ R : ℝ, ¬ guaranteed R ↔ certificate R := by
  sorry

end OMA.S_mse_3611711
