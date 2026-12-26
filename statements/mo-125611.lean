import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Application and relevance of Sobolev gradients

Source: https://mathoverflow.net/questions/125611 (shuhalo, CC BY-SA)
Credit: @PianothShaveck

The question asks for a comparison with competing methods for nonlinear
PDE and prescribes no performance criterion. We compare exact line search
for ordinary and Sobolev gradients. Neither dominates even for the same
nonlinear elliptic problem family, grid and starting data. This is a
mathematical comparison, not a measure of historical uptake or runtime.

Use the unit-mesh five-point discretization of -a Δu + u + u³ = 0 on a
periodic square. The energy has diffusion, quadratic and quartic terms.
The metric with parameter b is the discrete L² pairing plus b times the
pairing of forward differences. Thus b = 0 is ordinary descent and b = 1
is H¹ descent. The gradient represents the actual directional derivative.
-/

namespace OMA.S_mo_125611
noncomputable section

abbrev Grid (n : ℕ) := ZMod (2 * n + 2) × ZMod (2 * n + 2)
abbrev Data (n : ℕ) := Grid n → ℝ
variable {n : ℕ}

def dx (u : Data n) (p : Grid n) : ℝ := u (p + (1, 0)) - u p
def dy (u : Data n) (p : Grid n) : ℝ := u (p + (0, 1)) - u p

def energy (a : ℝ) (u : Data n) : ℝ :=
  ∑ p, (a / 2 * (dx u p ^ 2 + dy u p ^ 2) + 1 / 2 * u p ^ 2 + 1 / 4 * u p ^ 4)

def pairing (b : ℝ) (u v : Data n) : ℝ :=
  ∑ p, (u p * v p + b * (dx u p * dx v p + dy u p * dy v p))

def IsGradient (a b : ℝ) (u g : Data n) : Prop :=
  ∀ v : Data n, HasDerivAt (fun t : ℝ => energy a (u + t • v)) (pairing b g v) 0

def color (p : Grid n) : ZMod 2 :=
  ZMod.castHom (show 2 ∣ 2 * n + 2 by omega) (ZMod 2) (p.1 + p.2)

def start (n : ℕ) : Data n := fun p => if color p = 0 then 1 else -2

/-- On every even periodic grid the gradient is unique and the gradient
line hits the global minimum exactly at the indicated parameters. Thus
for a = 1/2 ordinary descent succeeds in one step and H¹ descent cannot,
while for a = 17/2 the reverse holds. All real step lengths are tested. -/
theorem main : ∀ (n : ℕ) (a b : ℝ), 0 < a → 0 ≤ b →
    (∃! g : Data n, IsGradient a b (start n) g) ∧
    ∀ g : Data n, IsGradient a b (start n) g → ∀ t : ℝ,
      (∀ w : Data n, energy a (start n - t • g) ≤ energy a w) ↔
      a = 1 / 2 + 8 * b ∧ t = 1 / 8 := by
  sorry

end
end OMA.S_mo_125611
