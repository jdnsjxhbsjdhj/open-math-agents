import Mathlib

/-!
# Tangent cones of Allen-Cahn limit geodesic nets: which vertices can fail to be immersed

Source: https://mathoverflow.net/questions/378285

At a vertex p of the limit geodesic net V of Allen-Cahn solutions on a surface, the edges leave p
in finitely many distinct unit directions e_j in T_p Sigma (identified with the complex plane),
with positive integer multiplicities theta_j, and the post recalls the balancing condition
sum of theta_j e_j = 0. Hutchinson-Tonegawa show that the limit density is odd exactly on the
reduced boundary of the limit phase set {u = 1}; going once around p the phase flips across
each odd multiplicity edge, so the number of odd multiplicity edges at p is even
(PhaseCompatible). V is locally a union of geodesics through p (immersed at p) iff every
direction is matched by the opposite direction with the same multiplicity.

main states: (0) PhaseCompatible is equivalent to the total multiplicity being even;
(1) every balanced, phase compatible vertex of total multiplicity at most 4 is immersed
(a line, a double line, or two crossing lines); (2) the 120 degree triple junction is balanced
but not phase compatible, so the standard non-immersed stationary nets (theta graphs) cannot
occur; (3) and (4) the bound 4 is sharp: there are balanced, phase compatible, non-immersed
vertices of total multiplicity 6, both with three double edges and with six simple edges.
Hence a non-immersed vertex of a limit net has total multiplicity at least 6.
-/

namespace OMA.S_mo_378285

/-- Distinct unit directions with positive integer multiplicities. -/
def IsAdmissible {n : ℕ} (e : Fin n → ℂ) (θ : Fin n → ℕ) : Prop :=
  Function.Injective e ∧ (∀ j, ‖e j‖ = 1) ∧ ∀ j, 0 < θ j

/-- The balancing (stationarity) condition at the vertex. -/
def IsBalanced {n : ℕ} (e : Fin n → ℂ) (θ : Fin n → ℕ) : Prop :=
  ∑ j, (θ j : ℂ) * e j = 0

/-- The two-phase (Hutchinson-Tonegawa parity) condition: evenly many odd multiplicity edges. -/
def PhaseCompatible {n : ℕ} (θ : Fin n → ℕ) : Prop :=
  Even (Finset.univ.filter (fun j => Odd (θ j))).card

/-- Locally a union of geodesics through the vertex: directions come in opposite pairs. -/
def IsLocallyImmersed {n : ℕ} (e : Fin n → ℂ) (θ : Fin n → ℕ) : Prop :=
  ∀ j, ∃ k, e k = -e j ∧ θ k = θ j

theorem main :
    (∀ (n : ℕ) (θ : Fin n → ℕ), PhaseCompatible θ ↔ Even (∑ j, θ j)) ∧
    (∀ (n : ℕ) (e : Fin n → ℂ) (θ : Fin n → ℕ), IsAdmissible e θ → IsBalanced e θ →
      PhaseCompatible θ → ∑ j, θ j ≤ 4 → IsLocallyImmersed e θ) ∧
    (∃ e : Fin 3 → ℂ, IsAdmissible e (fun _ => 1) ∧ IsBalanced e (fun _ => 1) ∧
      ¬ PhaseCompatible (fun _ : Fin 3 => 1) ∧ ¬ IsLocallyImmersed e (fun _ => 1)) ∧
    (∃ e : Fin 3 → ℂ, IsAdmissible e (fun _ => 2) ∧ IsBalanced e (fun _ => 2) ∧
      PhaseCompatible (fun _ : Fin 3 => 2) ∧ ∑ _j : Fin 3, 2 = 6 ∧
      ¬ IsLocallyImmersed e (fun _ => 2)) ∧
    (∃ e : Fin 6 → ℂ, IsAdmissible e (fun _ => 1) ∧ IsBalanced e (fun _ => 1) ∧
      PhaseCompatible (fun _ : Fin 6 => 1) ∧ ¬ IsLocallyImmersed e (fun _ => 1)) := by
  sorry

end OMA.S_mo_378285
