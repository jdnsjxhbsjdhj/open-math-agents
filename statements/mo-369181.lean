import Mathlib

/- MathOverflow 369181: how potential and dissipative terms enter the geodesic equation.

G is a Riemannian metric written in a chart, V a potential, R a friction form.
Lag G V R x t says that the curve x solves the Euler Lagrange equation
of L = G(v, v) / 2 - V with friction force -R(v, .) at time t.
With V = 0 and R = 0 this is the geodesic equation of G.

Part 1: friction is exactly the rate of loss of the energy G(v, v) / 2 + V.
Part 2 (Jacobi and Maupertuis): without friction, on the energy level E and where V < E, the motion
in the potential V is the geodesic motion of the metric (E - V) G after the change of time
dt / ds = 1 / (E - V). This is an equivalence, and the new speed is constant.
Part 3: the change of time exists. -/
namespace OMA.S_mo_369181

open Set

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/- Euler Lagrange equation with potential V and friction R. -/
def Lag (G : X → X →L[ℝ] X →L[ℝ] ℝ) (V : X → ℝ) (R : X → X →L[ℝ] X →L[ℝ] ℝ)
    (x : ℝ → X) (t : ℝ) : Prop :=
  ∀ w : X, deriv (fun s => G (x s) (deriv x s) w) t
      - fderiv ℝ G (x t) w (deriv x t) (deriv x t) / 2
    = - fderiv ℝ V (x t) w - R (x t) (deriv x t) w

/- Geodesic equation of the metric G. -/
def Geo (G : X → X →L[ℝ] X →L[ℝ] ℝ) (y : ℝ → X) (s : ℝ) : Prop :=
  Lag G (fun _ => 0) (fun _ => 0) y s

theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (G R : X → X →L[ℝ] X →L[ℝ] ℝ) (V : X → ℝ) (x : ℝ → X),
      ContDiff ℝ 1 G → (∀ q a b, G q a b = G q b a) → ContDiff ℝ 1 V → ContDiff ℝ 2 x →
      (∀ t, Lag G V R x t →
        HasDerivAt (fun s => G (x s) (deriv x s) (deriv x s) / 2 + V (x s))
          (- R (x t) (deriv x t) (deriv x t)) t) ∧
      (∀ (E : ℝ) (τ : ℝ → ℝ) (I : Set ℝ), IsOpen I →
        (∀ s ∈ I, V (x (τ s)) < E) →
        (∀ s ∈ I, HasDerivAt τ (1 / (E - V (x (τ s)))) s) →
        (∀ s ∈ I, G (x (τ s)) (deriv x (τ s)) (deriv x (τ s)) / 2 + V (x (τ s)) = E) →
        ∀ s ∈ I,
          (Geo (fun q => (E - V q) • G q) (x ∘ τ) s ↔ Lag G V (fun _ => 0) x (τ s)) ∧
          (E - V (x (τ s))) * G (x (τ s)) (deriv (x ∘ τ) s) (deriv (x ∘ τ) s) = 2) ∧
      (∀ E : ℝ, (∀ t, V (x t) < E) →
        ∃ (τ : ℝ → ℝ) (I : Set ℝ), IsOpen I ∧ range τ = univ ∧
          (∀ s ∈ I, HasDerivAt τ (1 / (E - V (x (τ s)))) s) ∧
          ∀ t : ℝ, ∃ s ∈ I, τ s = t) := by
  sorry

end OMA.S_mo_369181
