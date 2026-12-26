import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/519fed8f08ba959db0406568530ffd97797681bd/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H2.R1.lean

/-!
The cube case reduces to a question about integral invariants. The discriminant
of the short model is the cube of -2t. An admissible change multiplies it by
a twelfth power, so the semistable integral model still has cube discriminant.
In the scaled coordinate y the 3-division quartic is monic with coefficients
expressed in c₄ and c₆. A rational zero contradicts the no-isogeny hypothesis.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

open IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

/-- Existence of an integral model with coprime c₄ and discriminant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) →
    ∃ (W : WeierstrassCurve ℤ) (C : VariableChange ℚ),
      W.Δ ≠ 0 ∧ IsCoprime W.c₄ W.Δ ∧ C • E = W.baseChange ℚ

/-- Arithmetic root criterion for semistable integral models of cube discriminant. -/
def H2 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∃ t : ℚ, (W.Δ : ℚ) = t ^ 3) →
    ∃ y : ℚ, y ^ 4 - 6 * (W.c₄ : ℚ) * y ^ 2 - 8 * (W.c₆ : ℚ) * y -
      3 * (W.c₄ : ℚ) ^ 2 = 0

theorem main : H1 → H2 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro hmodel hroot A B hAB hcube E hss hno
  have hd : E.Δ = -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
    simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hE : E.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, hd]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hAB)
  obtain ⟨W,C,hW,hcop,hCE⟩ := hmodel E hss
  let u : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hu : u ≠ 0 := Units.ne_zero _
  have hdW : (W.Δ : ℚ) = u ^ 12 * E.Δ := by
    have h := congrArg WeierstrassCurve.Δ hCE
    rw [variableChange_Δ] at h
    simpa [u, WeierstrassCurve.baseChange, map_Δ] using h.symm
  have hcW : ∃ t : ℚ, (W.Δ : ℚ) = t ^ 3 := by
    obtain ⟨t,ht⟩ := hcube
    refine ⟨u ^ 4 * (-2 * t), ?_⟩
    rw [hdW, hd]
    linear_combination -8 * u ^ 12 * ht
  obtain ⟨y,hy⟩ := hroot W hW hcop hcW
  have h4 : (W.c₄ : ℚ) = u ^ 4 * (-48 * (A : ℚ)) := by
    have h := congrArg WeierstrassCurve.c₄ hCE
    rw [variableChange_c₄] at h
    have he : E.c₄ = -48 * (A : ℚ) := by
      simp [E, c₄, b₂, b₄] <;> ring
    rw [he] at h
    simpa [u, WeierstrassCurve.baseChange, map_c₄] using h.symm
  have h6 : (W.c₆ : ℚ) = u ^ 6 * (-864 * (B : ℚ)) := by
    have h := congrArg WeierstrassCurve.c₆ hCE
    rw [variableChange_c₆] at h
    have he : E.c₆ = -864 * (B : ℚ) := by
      simp [E, c₆, b₂, b₄, b₆] <;> ring
    rw [he] at h
    simpa [u, WeierstrassCurve.baseChange, map_c₆] using h.symm
  rw [h4,h6] at hy
  exfalso
  apply hno
  let z := y / (12 * u ^ 2)
  have hzy : y = 12 * u ^ 2 * z := by dsimp [z]; field_simp
  rw [hzy] at hy
  refine ⟨z, ?_⟩
  apply mul_left_cancel₀ (show (6912 : ℚ) * u ^ 8 ≠ 0 by positivity)
  linear_combination hy

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
