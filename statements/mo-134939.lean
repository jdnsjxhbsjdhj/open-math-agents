import Mathlib

/-!
# Complex time singularities as fixed points of the scaling flow at short times

Source: https://mathoverflow.net/questions/134939

The question asks for a relationship between the complex time singularities of solutions of the equations of motion of a
turbulent system and the UV fixed points of the renormalization group flow of the same system. `main` proves one for
systems x' = B(x, x) + L x + c with a continuous bilinear map B, for instance spectral truncations of the Navier-Stokes
equations or shell models, where L is the viscous term and c a constant force.

The renormalization transformation zooms in to short times around a complex time t₀: it sends x to the function
s ↦ lam • x (t₀ + lam * s), and the UV limit is lam → 0. `main` states:
(1) it is a flow on couplings, (B, L, c) going to (B, lam L, lam² c), so the inviscid unforced system is the UV limit;
(2) the solutions of this system on ℂ minus 0 fixed by all transformations are exactly a / s with a + B(a, a) = 0;
(3) if x has at most a pole of first order at t₀, then its rescalings converge to such a fixed point a / s, and x has a
singularity at t₀ if and only if the fixed point is not zero;
(4) perturbations s ^ (n - 1) v solve the linearization at the fixed point a / s iff B(a, v) + B(v, a) = (n - 1) v, and
then they scale with the exponent n;
(5) one solution can have singularities flowing to different nonzero fixed points;
(6) the bound in (3) is needed: there are singularities whose rescalings do not converge.
-/

namespace OMA.S_mo_134939

open Filter Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- `x` satisfies the equation of motion `x' = B(x, x) + L x + c` at the complex time `t`. -/
def SolvesAt (B : V →L[ℂ] V →L[ℂ] V) (L : V →L[ℂ] V) (c : V) (x : ℂ → V) (t : ℂ) : Prop :=
  HasDerivAt x (B (x t) (x t) + L (x t) + c) t

/-- The renormalization transformation around the complex time `t₀`. -/
noncomputable def rescale (lam t₀ : ℂ) (x : ℂ → V) : ℂ → V := fun s => lam • x (t₀ + lam * s)

/-- `x` has no singularity at `t₀`: it extends to an analytic function near `t₀`. -/
def RegularTime (x : ℂ → V) (t₀ : ℂ) : Prop := ∃ y : ℂ → V, AnalyticAt ℂ y t₀ ∧ x =ᶠ[𝓝[≠] t₀] y

theorem main :
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (B : V →L[ℂ] V →L[ℂ] V)
      (L : V →L[ℂ] V) (c : V),
      (∀ (x : ℂ → V) (t₀ lam s : ℂ), SolvesAt B L c x (t₀ + lam * s) →
        SolvesAt B (lam • L) (lam ^ 2 • c) (rescale lam t₀ x) s) ∧
      (∀ x : ℂ → V, ((∀ s, s ≠ 0 → SolvesAt B 0 0 x s) ∧ ∀ lam s, lam ≠ 0 → s ≠ 0 → rescale lam 0 x s = x s) ↔
        ∃ a : V, a + B a a = 0 ∧ ∀ s, s ≠ 0 → x s = s⁻¹ • a) ∧
      (∀ (x : ℂ → V) (t₀ : ℂ), (∀ᶠ t in 𝓝[≠] t₀, SolvesAt B L c x t) →
        (∃ M : ℝ, ∀ᶠ t in 𝓝[≠] t₀, ‖x t‖ ≤ M / ‖t - t₀‖) →
        ∃ a : V, a + B a a = 0 ∧
          (∀ s, s ≠ 0 → Tendsto (fun lam => rescale lam t₀ x s) (𝓝[≠] 0) (𝓝 (s⁻¹ • a))) ∧
          (RegularTime x t₀ ↔ a = 0)) ∧
      (∀ a : V, a + B a a = 0 → ∀ (v : V) (n : ℤ),
        ((∀ s : ℂ, s ≠ 0 → HasDerivAt (fun s : ℂ => s ^ (n - 1) • v)
          (B (s⁻¹ • a) (s ^ (n - 1) • v) + B (s ^ (n - 1) • v) (s⁻¹ • a)) s) ↔ B a v + B v a = ((n : ℂ) - 1) • v) ∧
        ∀ lam s : ℂ, lam ≠ 0 → s ≠ 0 →
          rescale lam 0 (fun s : ℂ => s ^ (n - 1) • v) s = lam ^ n • (s ^ (n - 1) • v))) ∧
    (∃ (B : ℂ × ℂ →L[ℂ] ℂ × ℂ →L[ℂ] ℂ × ℂ) (x : ℂ → ℂ × ℂ) (t₁ t₂ : ℂ) (a₁ a₂ : ℂ × ℂ),
      (∀ t, t ≠ t₁ → t ≠ t₂ → SolvesAt B 0 0 x t) ∧ a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₁ ≠ a₂ ∧
      (∀ s, s ≠ 0 → Tendsto (fun lam => rescale lam t₁ x s) (𝓝[≠] 0) (𝓝 (s⁻¹ • a₁))) ∧
      (∀ s, s ≠ 0 → Tendsto (fun lam => rescale lam t₂ x s) (𝓝[≠] 0) (𝓝 (s⁻¹ • a₂)))) ∧
    (∃ (B : ℂ × ℂ →L[ℂ] ℂ × ℂ →L[ℂ] ℂ × ℂ) (x : ℂ → ℂ × ℂ),
      (∀ t, t ≠ 0 → SolvesAt B 0 0 x t) ∧
      ∀ s, s ≠ 0 → ¬ ∃ b, Tendsto (fun lam => rescale lam 0 x s) (𝓝[≠] 0) (𝓝 b)) := by
  sorry

end OMA.S_mo_134939
