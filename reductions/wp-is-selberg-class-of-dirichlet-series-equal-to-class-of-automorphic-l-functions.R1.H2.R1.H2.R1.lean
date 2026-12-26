import OMAReductions.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1_H2_R1_H2_R1

open IsDedekindDomain NumberField
open OMA.S_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → 2 ≤ m → ∀ (n : Fin m → ℕ) (φ : (i : Fin m) → GLA ℚ (n i) → ℂ)
    (ω : Fin m → (Adeles ℚ)ˣ → ℂ), (∀ i, IsAutomorphicFactor (n i) (φ i) (ω i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (c : Fin m → HeightOneSpectrum (𝓞 ℚ) → ℕ → ℂ),
      (∀ i v, v ∉ S → IsSphericalHeckeEigenformAt (φ i) v (c i v)) →
      ∃ a : ℕ → ℂ, IsSelbergClass a ∧ EulerFactorsAgree a n c S

def H2 : Prop :=
  ∀ (m : ℕ), 300 < m → 2 ≤ m → ∀ (n : Fin m → ℕ) (φ : (i : Fin m) → GLA ℚ (n i) → ℂ)
    (ω : Fin m → (Adeles ℚ)ˣ → ℂ), (∀ i, IsAutomorphicFactor (n i) (φ i) (ω i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (c : Fin m → HeightOneSpectrum (𝓞 ℚ) → ℕ → ℂ),
      (∀ i v, v ∉ S → IsSphericalHeckeEigenformAt (φ i) v (c i v)) →
      ∃ a : ℕ → ℂ, IsSelbergClass a ∧ EulerFactorsAgree a n c S

theorem main : H1 → H2 → OMA.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1_H2_R1.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1_H2_R1_H2_R1
