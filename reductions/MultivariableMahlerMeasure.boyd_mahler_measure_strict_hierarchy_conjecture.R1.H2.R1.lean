import OMAReductions.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R1

/-!
# Base Dimension Split (`n = 1` vs. `2 ≤ n`) for `MultivariableMahlerMeasure.boyd_mahler_measure_strict_hierarchy_conjecture.R1.H2`

Splits the strict Mahler-measure hierarchy certificate step cleanly between the base separation
`n = 1` (two variables versus one variable, with the combined error threshold simplified to
`(24 * D * B : ℚ) / t`) and the higher-dimensional hierarchy `2 ≤ n`:
- `H1`: `n = 1` (`MvPolynomial (Fin 2) ℤ` separated from all nonzero `MvPolynomial (Fin 1) ℤ`);
- `H2`: `2 ≤ n` (`MvPolynomial (Fin (n + 1)) ℤ` separated from all nonzero `MvPolynomial (Fin n) ℤ`).
-/

namespace OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R1_H2_R1

/-- Base case `n = 1`: a nonzero 2-variable integer polynomial certified distinct from every
nonzero 1-variable integer polynomial via the simplified threshold `(24 * D * B : ℚ) / t`. -/
def H1 : Prop :=
  let approx (d : ℕ) (P : MvPolynomial (Fin d) ℤ) (B K : ℕ) : ℚ :=
    ∑ j ∈ Finset.range K, (1 / (j + 1 : ℚ)) *
      ∑ h ∈ Finset.range (j + 2),
        ((j + 1).choose h : ℚ) * (-1 : ℚ) ^ h / (B : ℚ) ^ (2 * h) *
          ∑ a ∈ (P ^ h).support, (((P ^ h).coeff a : ℤ) : ℚ) ^ 2
  ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧
    ∀ Q : MvPolynomial (Fin 1) ℤ, Q ≠ 0 → ∃ B D t : ℕ,
      (∑ a ∈ P.support, (P.coeff a).natAbs) ≤ B ∧
      (∑ a ∈ Q.support, (Q.coeff a).natAbs) ≤ B ∧ 0 < B ∧
      P.totalDegree ≤ D ∧ Q.totalDegree ≤ D ∧ 0 < D ∧ 0 < t ∧
      (24 * D * B : ℚ) / t <
        |approx 2 P B (t ^ (4 * D)) - approx 1 Q B (t ^ (4 * D))|

/-- Higher-dimensional hierarchy `2 ≤ n`: separation of `n + 1` variables from `n` variables. -/
def H2 : Prop :=
  let approx (d : ℕ) (P : MvPolynomial (Fin d) ℤ) (B K : ℕ) : ℚ :=
    ∑ j ∈ Finset.range K, (1 / (j + 1 : ℚ)) *
      ∑ h ∈ Finset.range (j + 2),
        ((j + 1).choose h : ℚ) * (-1 : ℚ) ^ h / (B : ℚ) ^ (2 * h) *
          ∑ a ∈ (P ^ h).support, (((P ^ h).coeff a : ℤ) : ℚ) ^ 2
  ∀ n : ℕ, 2 ≤ n → ∃ P : MvPolynomial (Fin (n + 1)) ℤ, P ≠ 0 ∧
    ∀ Q : MvPolynomial (Fin n) ℤ, Q ≠ 0 → ∃ B D t : ℕ,
      (∑ a ∈ P.support, (P.coeff a).natAbs) ≤ B ∧
      (∑ a ∈ Q.support, (Q.coeff a).natAbs) ≤ B ∧ 0 < B ∧
      P.totalDegree ≤ D ∧ Q.totalDegree ≤ D ∧ 0 < D ∧ 0 < t ∧
      (4 * D * 2 ^ (n + 1) * B : ℚ) / t + (4 * D * 2 ^ n * B : ℚ) / t <
        |approx (n + 1) P B (t ^ (4 * D)) - approx n Q B (t ^ (4 * D))|

theorem main :
    H1 → H2 →
      OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R1.H2 := by
  intro h1 h2 n hn
  by_cases hn1 : n = 1
  · subst hn1
    obtain ⟨P, hP, hdist⟩ := h1
    refine ⟨P, hP, fun Q hQ => ?_⟩
    obtain ⟨B, D, t, hBP, hBQ, hB, hDP, hDQ, hD, ht, hgap⟩ := hdist Q hQ
    refine ⟨B, D, t, hBP, hBQ, hB, hDP, hDQ, hD, ht, ?_⟩
    have hcoeff : (4 * D * 2 ^ (1 + 1) * B : ℚ) / t + (4 * D * 2 ^ 1 * B : ℚ) / t =
        (24 * D * B : ℚ) / t := by
      ring
    rwa [hcoeff]
  · exact h2 n (by omega)

end OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R1_H2_R1
