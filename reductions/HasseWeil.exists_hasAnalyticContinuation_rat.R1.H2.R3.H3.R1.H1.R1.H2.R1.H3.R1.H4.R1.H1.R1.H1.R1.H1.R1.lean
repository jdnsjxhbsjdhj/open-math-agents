import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_EllipticCurve_RubinSilverbergFamily.lean
-- Klein forms adapted from Fermat's Last Theorem in Lean 4, copyright 2026
-- Anthropic, PBC. Apache-2.0. The family is written in homogeneous coordinates.

/-!
# Rational pencils of Klein forms

Start with the short coefficients of the given curve. The determinant of
a linear pencil guarantees a nonconstant parameter and hence a pullback
to the universal model. The arithmetic input concerns the Galois action
at two rational parameters of the same pencil.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1

open Polynomial WeierstrassCurve
open scoped Classical

/-- Descent of a linear pencil of binary forms with specified initial values. -/
def H1 : Prop :=
  ∀ A B : ℚ, A ≠ 0 → B ≠ 0 → 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    ∃ a b : ℚ[X], a.eval 0 = A ∧ b.eval 0 = B ∧ IsCoprime a b ∧
      a.natDegree ≤ 20 ∧ b.natDegree ≤ 30 ∧
      4 * a.coeff 20 ^ 3 + 27 * b.coeff 30 ^ 2 ≠ 0 ∧
      let K := AlgebraicClosure ℚ
      ∃ α β γ δ : K, α * δ - β * γ ≠ 0 ∧
        let n := C α + C β * X
        let d := C γ + C δ * X
        let H := n ^ 20 - 228 * n ^ 15 * d ^ 5 + 494 * n ^ 10 * d ^ 10 + 228 * n ^ 5 * d ^ 15 + d ^ 20
        let T := n ^ 30 + 522 * n ^ 25 * d ^ 5 - 10005 * n ^ 20 * d ^ 10 -
          10005 * n ^ 10 * d ^ 20 - 522 * n ^ 5 * d ^ 25 + d ^ 30
        a.map (algebraMap ℚ K) = C (-1 / 48) * H ∧ b.map (algebraMap ℚ K) = C (1 / 864) * T

/-- Inversion of the projective parameter in the rational function field. -/
def H2 : Prop :=
  ∀ a b : ℚ[X],
    (let K := AlgebraicClosure ℚ
     ∃ α β γ δ : K, α * δ - β * γ ≠ 0 ∧
       let n := C α + C β * X
       let d := C γ + C δ * X
       let H := n ^ 20 - 228 * n ^ 15 * d ^ 5 + 494 * n ^ 10 * d ^ 10 + 228 * n ^ 5 * d ^ 15 + d ^ 20
       let T := n ^ 30 + 522 * n ^ 25 * d ^ 5 - 10005 * n ^ 20 * d ^ 10 -
         10005 * n ^ 10 * d ^ 20 - 522 * n ^ 5 * d ^ 25 + d ^ 30
       a.map (algebraMap ℚ K) = C (-1 / 48) * H ∧ b.map (algebraMap ℚ K) = C (1 / 864) * T) →
      let L := RatFunc (AlgebraicClosure ℚ)
      let u : L := RatFunc.X
      let H := u ^ 20 - 228 * u ^ 15 + 494 * u ^ 10 + 228 * u ^ 5 + 1
      let T := u ^ 30 + 522 * u ^ 25 - 10005 * u ^ 20 - 10005 * u ^ 10 - 522 * u ^ 5 + 1
      ∃ r s : L, s ≠ 0 ∧ aeval r a = s ^ 2 * (-H / 48) ∧ aeval r b = s ^ 3 * (T / 864)

/-- Two smooth rational specialisations have isomorphic geometric 5-torsion
with its Galois action, expressed directly in the original integral models. -/
def H3 : Prop :=
  ∀ (a b : ℚ[X]) (W V : WeierstrassCurve ℤ) (t : ℚ), W.Δ ≠ 0 → V.Δ ≠ 0 →
    a.eval 0 = -27 * (W.c₄ : ℚ) → b.eval 0 = -54 * (W.c₆ : ℚ) →
    a.eval t = -27 * (V.baseChange ℚ).c₄ → b.eval t = -54 * (V.baseChange ℚ).c₆ →
    (let K := AlgebraicClosure ℚ
     ∃ α β γ δ : K, α * δ - β * γ ≠ 0 ∧
       let n := C α + C β * X
       let d := C γ + C δ * X
       let H := n ^ 20 - 228 * n ^ 15 * d ^ 5 + 494 * n ^ 10 * d ^ 10 + 228 * n ^ 5 * d ^ 15 + d ^ 20
       let T := n ^ 30 + 522 * n ^ 25 * d ^ 5 - 10005 * n ^ 20 * d ^ 10 -
         10005 * n ^ 10 * d ^ 20 - 522 * n ^ 5 * d ^ 25 + d ^ 30
       a.map (algebraMap ℚ K) = C (-1 / 48) * H ∧ b.map (algebraMap ℚ K) = C (1 / 864) * T) →
    let K := AlgebraicClosure ℚ
    let T := fun U : WeierstrassCurve ℤ => AddSubgroup.torsionBy (U.baseChange K).toAffine.Point 5
    ∃ e : T W ≃+ T V, ∀ (σ : K ≃ₐ[ℚ] K) (P Q : T W),
      Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = Q.val →
      Affine.Point.map (W' := V.toAffine) σ.toAlgHom (e P).val = (e Q).val

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro pencils invert transport W hΔ _ _ h4 h6
  let A := -27 * (W.c₄ : ℚ)
  let B := -54 * (W.c₆ : ℚ)
  have ha : A ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr h4)
  have hb : B ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr h6)
  have hd : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    have hr : 1728 * (W.Δ : ℚ) = (W.c₄ : ℚ) ^ 3 - (W.c₆ : ℚ) ^ 2 := by
      exact_mod_cast W.c_relation
    have e : 4 * A ^ 3 + 27 * B ^ 2 = -78732 * 1728 * (W.Δ : ℚ) := by
      unfold A B
      linear_combination 78732 * hr
    rw [e]
    exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hΔ)
  obtain ⟨a, b, ea, eb, co, da, db, top, p⟩ := pencils A B ha hb hd
  refine ⟨a, b, ea, eb, co, da, db, top, ?_, invert a b p⟩
  intro t V hA hB hV
  exact transport a b W V t hΔ hV ea eb hA hB p

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
