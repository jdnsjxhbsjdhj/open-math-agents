import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exponential family in the functional equation
The question gives fₐ(x) = exp(a x) as an example. For a > 0 each fₐ is
strictly increasing, and choosing F(x,y) = x+y and a₁(a) = a₂(a) = a
satisfies the equation. The positivity restriction ensures monotonicity.

Source: https://mathoverflow.net/questions/457190
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_457190

namespace Law

variable {I : Type*}

def Admits (f : I → ℝ → ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ a, ∃ b c, ∀ x y, f a (F x y) = f b x * f c y

noncomputable def candidate (f : I → ℝ → ℝ) (o i j : I) (x y : ℝ) : ℝ :=
  Function.invFun (f o) (f i x * f j y)

noncomputable section

def scale (g : ℝ → ℝ) := g 1 - g 0
def u (K : ℝ → ℝ → ℝ) (x : ℝ) := scale (K x)
def v (K : ℝ → ℝ → ℝ) (y : ℝ) := K 1 y - K 0 y
def delta (K : ℝ → ℝ → ℝ) := scale (u K)

-- The last three equalities test the available scales without division.
def Test (f : I → ℝ → ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  0 < delta K ∧ (∀ x y, delta K * K x y = u K x * v K y) ∧
  ∃ b c, scale (f b) * scale (f c) = delta K ∧
    (∀ x, scale (f c) * f b x = u K x) ∧ (∀ y, scale (f b) * f c y = v K y)

end

end Law

theorem main : ∀ a : ℝ, 0 < a →
    StrictMono (fun x : ℝ => Real.exp (a*x)) ∧
    ∀ x y : ℝ, Real.exp (a*(x+y)) = Real.exp (a*x) * Real.exp (a*y) := by sorry

end OMA.S_mo_457190
