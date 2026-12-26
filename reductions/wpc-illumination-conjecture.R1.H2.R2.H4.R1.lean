import OMAReductions.R_wpc_illumination_conjecture_R1_H2_R2

/-!
Split H4 interval 5 ≤ n at n = 305.
-/

namespace OMA.R_wpc_illumination_conjecture_R1_H2_R2_H4_R1

open OMA.S_wpc_illumination_conjecture (CoveredBy IsParallelepiped)

def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 305 → ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K → IsCompact K →
    (interior K).Nonempty → ¬ IsParallelepiped K → CoveredBy K (2 ^ n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 305 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K → IsCompact K →
    (interior K).Nonempty → ¬ IsParallelepiped K → CoveredBy K (2 ^ n - 1)

theorem main : H1 → H2 → OMA.R_wpc_illumination_conjecture_R1_H2_R2.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 305
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_wpc_illumination_conjecture_R1_H2_R2_H4_R1
