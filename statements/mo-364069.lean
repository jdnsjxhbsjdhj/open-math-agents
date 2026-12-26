import Mathlib

/-!
# A finite volume theory of Wilsonian renormalization and the one dimensional Ising flow

Source: https://mathoverflow.net/questions/364069

A renormalization step is a stochastic block kernel T from fine configurations X to coarse
configurations Y. It acts on measures by push forward and on Hamiltonians by integrating out.
-/

namespace OMA.S_mo_364069

open Filter Topology

variable {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W]

def IsBlockKernel (T : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ T x y) ∧ (∀ x, ∑ y, T x y = 1) ∧ ∀ y, ∃ x, 0 < T x y

noncomputable def partZ (H : X → ℝ) : ℝ := ∑ x, Real.exp (-H x)

noncomputable def gibbs (H : X → ℝ) (x : X) : ℝ := Real.exp (-H x) / partZ H

def push (T : X → Y → ℝ) (μ : X → ℝ) (y : Y) : ℝ := ∑ x, μ x * T x y

noncomputable def rg (T : X → Y → ℝ) (H : X → ℝ) (y : Y) : ℝ :=
  -Real.log (∑ x, Real.exp (-H x) * T x y)

def comp (T : X → Y → ℝ) (U : Y → W → ℝ) (x : X) (w : W) : ℝ := ∑ y, T x y * U y w

def spin (b : Bool) : ℝ := if b then 1 else -1

noncomputable def ringZ (N : ℕ) [NeZero N] (K : ℝ) : ℝ :=
  ∑ s : Fin N → Bool, Real.exp (K * ∑ i, spin (s i) * spin (s (i + 1)))

noncomputable def R (K : ℝ) : ℝ := Real.log (Real.cosh (2 * K)) / 2

theorem main :
    (∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] (T : X → Y → ℝ) (H : X → ℝ),
      IsBlockKernel T →
        partZ (rg T H) = partZ H ∧
        gibbs (rg T H) = push T (gibbs H) ∧
        (∀ H' : Y → ℝ, partZ H' = partZ H → gibbs H' = push T (gibbs H) → H' = rg T H) ∧
        (∀ O : Y → ℝ, ∑ y, gibbs (rg T H) y * O y = ∑ x, gibbs H x * ∑ y, T x y * O y)) ∧
    (∀ (X Y W : Type) [Fintype X] [Fintype Y] [Fintype W] (T : X → Y → ℝ) (U : Y → W → ℝ)
      (H : X → ℝ), IsBlockKernel T → IsBlockKernel U → rg (comp T U) H = rg U (rg T H)) ∧
    (∀ (N : ℕ) [NeZero N] [NeZero (N * 2)] (K : ℝ),
      ringZ (N * 2) K = Real.exp (N * (Real.log 2 + R K)) * ringZ N (R K)) ∧
    (∀ K, Real.tanh (R K) = Real.tanh K ^ 2) ∧
    (∀ K, R K = K ↔ K = 0) ∧
    (∀ K, Tendsto (fun n => R^[n] K) atTop (𝓝 0)) ∧
    HasDerivAt R 0 0 ∧ HasDerivAt (fun t : ℝ => t ^ 2) 2 1 := by
  sorry

end OMA.S_mo_364069
