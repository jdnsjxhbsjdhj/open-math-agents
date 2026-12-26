import OMAReductions.R_wp_zauner_s_conjecture_R1_H2_R1

/-!
Split tail 4 ≤ d at d = 20.
-/

namespace OMA.R_wp_zauner_s_conjecture_R1_H2_R1_H2_R1

open Complex OMA.S_wp_zauner_s_conjecture

def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≤ 20 → ∀ [NeZero d], ∃ φ : ZMod d → ℂ, herm d φ φ = 1 ∧ ∀ c : ZMod d × ZMod d, c ≠ (0, 0) → ‖herm d φ (displace d c.1 c.2 φ)‖ ^ 2 = 1 / ((d : ℝ) + 1)

def H2 : Prop :=
  ∀ d : ℕ, 20 < d → ∀ [NeZero d], ∃ φ : ZMod d → ℂ, herm d φ φ = 1 ∧ ∀ c : ZMod d × ZMod d, c ≠ (0, 0) → ‖herm d φ (displace d c.1 c.2 φ)‖ ^ 2 = 1 / ((d : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_wp_zauner_s_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 d hd
  by_cases hle : d ≤ 20
  · exact h1 d hd hle
  · exact h2 d (by omega)

end OMA.R_wp_zauner_s_conjecture_R1_H2_R1_H2_R1
