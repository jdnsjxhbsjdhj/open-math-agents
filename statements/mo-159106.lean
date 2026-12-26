import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
Source: https://mathoverflow.net/questions/159106
Credit: @Kay0k1

Mirabolic height obstruction on right coset covers; rank-one failure of decay.
Use a real-place contragredient action with a nonzero covector fixed
by the rational subgroup and a central ray acting by positive scalars.
Every covering set has unbounded covector height. A central-ray-invariant
function satisfying even first-order decay there must vanish everywhere.
In rank one the mirabolic is trivial and cuspidality imposes no proper
parabolic conditions, so the constant function gives a counterexample
for full height. No assertion about decay modulo center or higher-rank
cuspidality. The real-place action and ray are supplied as data.
-/

namespace OMA.S_mo_159106

def firstOrder {G : Type} (D : Set G) (H : G → ℝ) (f : G → ℂ) : Prop :=
  ∃ C : ℝ, ∀ g ∈ D, H g * ‖f g‖ ≤ C

theorem main :
    ∀ (G V : Type) [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
      (ρ : G →* (V →L[ℝ] V)) (P : Subgroup G) (v : V) (z : ℝ → G)
      (D : Set G), v ≠ 0 → (∀ p ∈ P, ρ p v = v) →
      (∀ t : ℝ, 0 < t → ∀ w, ρ (z t) w = t • w) →
      (∀ g, ∃ d ∈ D, ∃ p ∈ P, d = g * p) →
      (∀ C : ℝ, ∃ d ∈ D, C < ‖ρ d v‖) ∧
      (∀ f : G → ℂ, (∀ g p, p ∈ P → f (g*p) = f g) →
        (∀ t : ℝ, 0 < t → ∀ g, f (z t * g) = f g) →
        firstOrder D (fun g => ‖ρ g v‖) f → ∀ g, f g = 0) ∧
      ¬ firstOrder D (fun g => ‖ρ g v‖) (fun _ => 1) := by
  sorry

end OMA.S_mo_159106
