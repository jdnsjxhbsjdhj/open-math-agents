import OMAReductions.R_mo_264083_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_264083_R1_H2_R1_H2_R1

open OMA.S_mo_264083 (ChartPair SphereMetric CurvatureSign SmoothTopologyPath)

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 8 ≤ n → ∀ g : ChartPair n, SphereMetric g → CurvatureSign g false →
    (¬ ∃ w : Bool → OMA.S_mo_264083.Point n → ℝ,
      ∀ c x, g c x = Real.exp (-2 * w c x) • (1 : Matrix (Fin n) (Fin n) ℝ)) →
    ∃ path : unitInterval → ChartPair n,
      path 0 = g ∧ SmoothTopologyPath path ∧
      (∀ t, SphereMetric (path t) ∧ CurvatureSign (path t) false) ∧
      CurvatureSign (path 1) true

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 8 ≤ n → ∀ g : ChartPair n, SphereMetric g → CurvatureSign g false →
    (¬ ∃ w : Bool → OMA.S_mo_264083.Point n → ℝ,
      ∀ c x, g c x = Real.exp (-2 * w c x) • (1 : Matrix (Fin n) (Fin n) ℝ)) →
    ∃ path : unitInterval → ChartPair n,
      path 0 = g ∧ SmoothTopologyPath path ∧
      (∀ t, SphereMetric (path t) ∧ CurvatureSign (path t) false) ∧
      CurvatureSign (path 1) true

theorem main : H1 → H2 → OMA.R_mo_264083_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_mo_264083_R1_H2_R1_H2_R1
