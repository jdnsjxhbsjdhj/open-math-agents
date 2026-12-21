import Mathlib.Data.Real.Basic

namespace OMA.S_mo_115558

/-- The strip in the question. -/
def InDomain (c : ℝ) (z : ℝ × ℝ) : Prop :=
  0 ≤ z.1 ∧ z.1 ≤ c ∧ 0 ≤ z.2

noncomputable def ratio (c : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.1 / (c + z.2)

/-- A convex piecewise-linear function is a maximum of affine functions.
Repeated pieces allow fewer than `k` pieces. -/
def MaxOfAffine (k : ℕ) (g : ℝ × ℝ → ℝ) : Prop :=
  ∃ a b d : Fin k → ℝ, ∀ z : ℝ × ℝ,
    (∀ i, a i * z.1 + b i * z.2 + d i ≤ g z) ∧
    (∃ i, g z = a i * z.1 + b i * z.2 + d i)

/-- Upper bounds and optimality are both compared pointwise on the strip. -/
def IsLeastMajorant (c : ℝ) (k : ℕ) (g : ℝ × ℝ → ℝ) : Prop :=
  MaxOfAffine k g ∧ (∀ z, InDomain c z → ratio c z ≤ g z) ∧
    ∀ h : ℝ × ℝ → ℝ, MaxOfAffine k h →
      (∀ z, InDomain c z → ratio c z ≤ h z) →
        ∀ z, InDomain c z → g z ≤ h z

/-!
## Sharp uniform affine majorants with one and two pieces (MO 115558)
Source: https://mathoverflow.net/questions/115558 and issue #183846.
The loss is the worst additive excess on the full strip, not a pointwise
least element. The maximum of two affine planes permits repeated planes.
-/
namespace UniformMajorant
noncomputable section

def Bound (c E : ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ c → 0 ≤ y →
    x/(c+y) ≤ g x y ∧ g x y ≤ x/(c+y) + E

def Plane (g : ℝ → ℝ → ℝ) : Prop :=
  ∃ a b d : ℝ, ∀ x y, g x y = a*x + b*y + d

end
end UniformMajorant

/-- The pointwise optimum for a prescribed upper bound on the number of affine pieces. -/
theorem main :
    ∀ c : ℝ, 0 < c →
      IsLeastMajorant c 1 (fun z => z.1 / c) ∧
      (∀ k : ℕ, 2 ≤ k → ¬ ∃ g : ℝ × ℝ → ℝ, IsLeastMajorant c k g) := by
  sorry

end OMA.S_mo_115558
