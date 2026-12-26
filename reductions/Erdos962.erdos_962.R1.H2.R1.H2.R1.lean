import OMAReductions.R_Erdos962_erdos_962_R1_H2_R1

/-!
Split H2 interval 4 ≤ d at d = 304.
-/

namespace OMA.R_Erdos962_erdos_962_R1_H2_R1_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≤ 304 → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
    Erdos962.Erdos962Prop n r →
    Real.log (r : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 2 + (1 : ℝ) / (d : ℝ))

def H2 : Prop :=
  ∀ d : ℕ, 304 < d → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
    Erdos962.Erdos962Prop n r →
    Real.log (r : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 2 + (1 : ℝ) / (d : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos962_erdos_962_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 304
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_Erdos962_erdos_962_R1_H2_R1_H2_R1
