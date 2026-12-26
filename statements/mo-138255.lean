import Mathlib

/-!
# A shock of arbitrary strength crossing rarefaction waves: an explicit solution

Source: https://mathoverflow.net/questions/138255

The question asks for explicit one-dimensional solutions of the interaction of a rarefaction
with a shock of arbitrary strength, where the entropy jump cannot be neglected. The theorem
gives a closed-form family for the full (non-isentropic) Euler equations of an ideal gas with
adiabatic exponent 3.

Ahead of the shock is the region where two centred rarefaction waves overlap: u + a is constant
on the rays through one point of the line t = 0 and u - a on the rays through another one.
For every pressure ratio σ > 1 the shock moves along x = c t - S, and both the flow ahead and the
flow behind solve the conservation laws of mass, momentum and energy for all t > 0. Across the
front the three Rankine-Hugoniot conditions hold, the pressure ratio is σ, the entropy strictly
increases, and Lax's inequalities hold for the forward acoustic family. The interaction with a
single centred fan, and other adiabatic exponents, are not covered.
-/

namespace OMA.S_mo_138255

/-- The conservation law q_t + f_x = 0 at the point (x, t), with existing derivatives. -/
def ConservedAt (q f : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  ∃ a b : ℝ, HasDerivAt (fun s => q x s) a t ∧ HasDerivAt (fun y => f y t) b x ∧ a + b = 0

/-- A state field of the gas: density, velocity and pressure as functions of x and t. -/
structure Flow where
  ρ : ℝ → ℝ → ℝ
  u : ℝ → ℝ → ℝ
  p : ℝ → ℝ → ℝ

namespace Flow

/-- Momentum density. -/
def mom (F : Flow) (x t : ℝ) : ℝ := F.ρ x t * F.u x t

/-- Momentum flux. -/
def momFlux (F : Flow) (x t : ℝ) : ℝ := F.ρ x t * F.u x t ^ 2 + F.p x t

/-- Total energy density of an ideal gas with adiabatic exponent 3. -/
noncomputable def energy (F : Flow) (x t : ℝ) : ℝ :=
  F.p x t / (3 - 1) + F.ρ x t * F.u x t ^ 2 / 2

/-- Energy flux. -/
noncomputable def energyFlux (F : Flow) (x t : ℝ) : ℝ := F.u x t * (F.energy x t + F.p x t)

/-- Sound speed for the adiabatic exponent 3. -/
noncomputable def sound (F : Flow) (x t : ℝ) : ℝ := Real.sqrt (3 * F.p x t / F.ρ x t)

/-- The full Euler equations at a point. -/
def EulerAt (F : Flow) (x t : ℝ) : Prop :=
  ConservedAt F.ρ F.mom x t ∧ ConservedAt F.mom F.momFlux x t ∧
    ConservedAt F.energy F.energyFlux x t

end Flow

/-- The Rankine-Hugoniot conditions at (x, t) for a discontinuity of speed c between F and G. -/
def RankineHugoniot (F G : Flow) (c x t : ℝ) : Prop :=
  c * (G.ρ x t - F.ρ x t) = G.mom x t - F.mom x t ∧
  c * (G.mom x t - F.mom x t) = G.momFlux x t - F.momFlux x t ∧
  c * (G.energy x t - F.energy x t) = G.energyFlux x t - F.energyFlux x t

/-- The uniformly expanding flow with constants r, v, P. -/
noncomputable def expanding (r v P : ℝ) : Flow where
  ρ := fun _ t => r / t
  u := fun x t => (x + v) / t
  p := fun _ t => P / t ^ 3

theorem main :
    ∀ r₀ v₀ P₀ c σ : ℝ, 0 < r₀ → 0 < P₀ → 1 < σ →
      ∃ r₁ v₁ S xl xr : ℝ, xl < xr ∧
        (∀ x t : ℝ, 0 < t →
          -- the flow ahead is the overlap of two centred rarefaction waves
          (expanding r₀ v₀ P₀).u x t + (expanding r₀ v₀ P₀).sound x t = (x - xl) / t ∧
          (expanding r₀ v₀ P₀).u x t - (expanding r₀ v₀ P₀).sound x t = (x - xr) / t ∧
          -- both flows solve the Euler equations and are physical
          (expanding r₀ v₀ P₀).EulerAt x t ∧ (expanding r₁ v₁ (σ * P₀)).EulerAt x t ∧
          0 < (expanding r₀ v₀ P₀).ρ x t ∧ 0 < (expanding r₀ v₀ P₀).p x t ∧
          0 < (expanding r₁ v₁ (σ * P₀)).ρ x t ∧
          (expanding r₁ v₁ (σ * P₀)).p x t = σ * (expanding r₀ v₀ P₀).p x t ∧
          -- the entropy function p / ρ^3 is strictly larger behind the shock
          (expanding r₀ v₀ P₀).p x t / (expanding r₀ v₀ P₀).ρ x t ^ 3 <
            (expanding r₁ v₁ (σ * P₀)).p x t / (expanding r₁ v₁ (σ * P₀)).ρ x t ^ 3) ∧
        (∀ t : ℝ, 0 < t →
          RankineHugoniot (expanding r₀ v₀ P₀) (expanding r₁ v₁ (σ * P₀)) c (c * t - S) t ∧
          -- Lax: supersonic ahead, subsonic behind, gas crosses the front from right to left
          (expanding r₀ v₀ P₀).u (c * t - S) t + (expanding r₀ v₀ P₀).sound (c * t - S) t < c ∧
          (expanding r₁ v₁ (σ * P₀)).u (c * t - S) t < c ∧
          c < (expanding r₁ v₁ (σ * P₀)).u (c * t - S) t
            + (expanding r₁ v₁ (σ * P₀)).sound (c * t - S) t) := by
  sorry

end OMA.S_mo_138255
