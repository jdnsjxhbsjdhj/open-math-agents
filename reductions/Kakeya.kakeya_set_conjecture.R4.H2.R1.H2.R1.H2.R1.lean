import OMAReductions.R_Kakeya_kakeya_set_conjecture_R4_H2_R1_H2_R1

/-!
Split tail 4 ≤ n at n = 304.
-/

namespace OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1_H2_R1_H2_R1

open MeasureTheory Filter Metric
open scoped ENNReal

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → ∀ η : ℝ, 0 < η → ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet A → ENNReal.ofReal (δ ^ n) < volume A →
      volume A < ENNReal.ofReal (δ ^ ((n : ℝ) * η)) →
      (∫⁻ ω, (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ),
        ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / ENNReal.ofReal (c * δ ^ (n - 1)))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) ≤
        ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (n : ℝ)) *
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ ^
            (1 - 1 / (n : ℝ))

/-- The mass of an indicator on a measurable slice is the volume of the intersection. -/

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → ∀ η : ℝ, 0 < η → ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet A → ENNReal.ofReal (δ ^ n) < volume A →
      volume A < ENNReal.ofReal (δ ^ ((n : ℝ) * η)) →
      (∫⁻ ω, (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ),
        ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / ENNReal.ofReal (c * δ ^ (n - 1)))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) ≤
        ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (n : ℝ)) *
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ ^
            (1 - 1 / (n : ℝ))

/-- The mass of an indicator on a measurable slice is the volume of the intersection. -/

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 304
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1_H2_R1_H2_R1
