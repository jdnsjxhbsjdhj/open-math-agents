import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1

-- Credit: @bigdegenenergy

/-!
Splits the weight-1 Langlands-Tunnell residual modularity step
`OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1.H1`
by the projective image of the mod-3 Galois representation of `E : y^2 = x^3 + A x + B`.

The projective image of `ρ̄_(E,3)` in `PGL₂(𝔽₃) ≅ S₄` acts on the four roots of the 3-division
polynomial `ψ₃ = 3x^4 + 6Ax^2 + 12Bx - A^2` (the four lines of `E[3]`). The cubic resolvent of
`ψ₃ / 3` is `(y - 2A/3)^3 - (16/27)(4A^3 + 27B^2)`, so it has a rational root exactly when
`2 (4A^3 + 27B^2)` is a rational cube (equivalently, the discriminant `Δ = -16 (4A^3 + 27B^2)`
is a rational cube). When `ψ₃` has no rational root (no rational 3-isogeny), this gives:

1. `H1` (dihedral case): `Δ` is a cube, so the projective image lies in a dihedral group `D₄`.
   The Artin lift is induced from a quadratic field (Hecke theta series). For semistable `E`,
   `Δ` a cube makes `ρ̄` unramified outside `3` and finite at `3`, so by Serre-type level
   arguments this case is expected to be empty.
2. `H2` (exceptional case): `Δ` is not a cube, so the projective image is `A₄` or `S₄`
   (Langlands for `A₄`, Tunnell for `S₄`).

`main` combines the two cases by excluded middle.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup Filter OnePoint
open scoped Classical ModularForm Topology MatrixGroups

/-- Dihedral case: weight-1 residual modularity when `2 (4A^3 + 27B^2)` is a rational cube
(the cubic resolvent of the 3-division polynomial has a rational root). -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∃ t : ℚ, 2 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) = t ^ 3) →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) →
    (¬ ∃ x : ℚ, 3 * x ^ 4 + 6 * (A : ℚ) * x ^ 2 + 12 * (B : ℚ) * x - (A : ℚ) ^ 2 = 0) →
    ∃ M : ℕ, 0 < M ∧ 3 ∣ M ∧
      ∃ (g₁ : CuspForm ((Gamma1 M).map (mapGL ℝ)) 1) (a b : ℕ → ℤ),
        (∀ γ ∈ Gamma0 M,
          (g₁ : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
            (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (g₁ : ℍ → ℂ)) ∧
        (qExpansion 1 g₁).coeff 1 = 1 ∧
        (∀ n : ℕ, (qExpansion 1 g₁).coeff n =
          (a n : ℂ) + (b n : ℂ) * (Complex.I * Real.sqrt 2)) ∧
        let K : ℕ := 3 * M * (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs
        ∀ p : ℕ, p.Prime → ¬ p ∣ K →
          (((a p - b p : ℤ) : ZMod 3) = (E.LFunction p : ZMod 3)) ∧
          ∀ n : ℕ,
            (qExpansion 1 g₁).coeff (p * n) +
              (if p % 3 = 1 then (1 : ℂ) else -1) *
                (if p ∣ n then (qExpansion 1 g₁).coeff (n / p) else 0) =
              (qExpansion 1 g₁).coeff p * (qExpansion 1 g₁).coeff n

/-- Exceptional case (`A₄` / `S₄` projective image): weight-1 residual modularity when
`2 (4A^3 + 27B^2)` is not a rational cube. -/
def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (¬ ∃ t : ℚ, 2 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) = t ^ 3) →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) →
    (¬ ∃ x : ℚ, 3 * x ^ 4 + 6 * (A : ℚ) * x ^ 2 + 12 * (B : ℚ) * x - (A : ℚ) ^ 2 = 0) →
    ∃ M : ℕ, 0 < M ∧ 3 ∣ M ∧
      ∃ (g₁ : CuspForm ((Gamma1 M).map (mapGL ℝ)) 1) (a b : ℕ → ℤ),
        (∀ γ ∈ Gamma0 M,
          (g₁ : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
            (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (g₁ : ℍ → ℂ)) ∧
        (qExpansion 1 g₁).coeff 1 = 1 ∧
        (∀ n : ℕ, (qExpansion 1 g₁).coeff n =
          (a n : ℂ) + (b n : ℂ) * (Complex.I * Real.sqrt 2)) ∧
        let K : ℕ := 3 * M * (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs
        ∀ p : ℕ, p.Prime → ¬ p ∣ K →
          (((a p - b p : ℤ) : ZMod 3) = (E.LFunction p : ZMod 3)) ∧
          ∀ n : ℕ,
            (qExpansion 1 g₁).coeff (p * n) +
              (if p % 3 = 1 then (1 : ℂ) else -1) *
                (if p ∣ n then (qExpansion 1 g₁).coeff (n / p) else 0) =
              (qExpansion 1 g₁).coeff p * (qExpansion 1 g₁).coeff n

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 A B hAB
  by_cases hc : ∃ t : ℚ, 2 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) = t ^ 3
  · exact h1 A B hAB hc
  · exact h2 A B hAB hc

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
