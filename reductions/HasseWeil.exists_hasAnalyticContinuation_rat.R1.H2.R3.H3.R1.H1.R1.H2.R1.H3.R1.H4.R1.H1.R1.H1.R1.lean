import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_EllipticCurve_RubinSilverbergFamily.lean
-- Klein forms adapted from Fermat's Last Theorem in Lean 4, copyright 2026
-- Anthropic, PBC. Apache-2.0. The parameter is rescaled over the rationals.

/-!
# Descending a short family to integral coefficients

It suffices to find a rational pencil with coprime coefficients.
A dilation t ↦ mt clears all denominators in the adjustments to a₄ and a₆.
At infinity this multiplies the discriminant coefficient by m⁶⁰.
In the Klein comparison it divides the parameter by m.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1

open Polynomial WeierstrassCurve
open scoped Classical

private lemma eval_bridge (f : ℤ[X]) (t : ℤ) :
    (f.map (Int.castRingHom ℚ)).eval (t : ℚ) = ((f.eval t : ℤ) : ℚ) := by
  rw [eval_map]
  exact eval₂_at_apply (p := f) (Int.castRingHom ℚ) t

private lemma dilate_degree (a : ℚ[X]) (m : ℚ) {n : ℕ} (h : a.natDegree ≤ n) :
    (a.comp (C m * X)).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [comp_C_mul_X_coeff, coeff_eq_zero_of_natDegree_lt (h.trans_lt hk), zero_mul]

/-- Rational parametrisation with a 5-torsion comparison on nonsingular fibres. -/
def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0) → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
    ∃ a b : ℚ[X],
      a.eval 0 = -27 * (W.c₄ : ℚ) ∧ b.eval 0 = -54 * (W.c₆ : ℚ) ∧
      IsCoprime a b ∧ a.natDegree ≤ 20 ∧ b.natDegree ≤ 30 ∧
      4 * a.coeff 20 ^ 3 + 27 * b.coeff 30 ^ 2 ≠ 0 ∧
      (∀ (t : ℚ) (V : WeierstrassCurve ℤ),
        a.eval t = -27 * (V.baseChange ℚ).c₄ →
        b.eval t = -54 * (V.baseChange ℚ).c₆ → V.Δ ≠ 0 →
          let K := AlgebraicClosure ℚ
          let T := fun U : WeierstrassCurve ℤ => AddSubgroup.torsionBy (U.baseChange K).toAffine.Point 5
          ∃ e : T W ≃+ T V, ∀ (σ : K ≃ₐ[ℚ] K) (P Q : T W),
            Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = Q.val →
            Affine.Point.map (W' := V.toAffine) σ.toAlgHom (e P).val = (e Q).val) ∧
      let L := RatFunc (AlgebraicClosure ℚ)
      let u : L := RatFunc.X
      let H := u ^ 20 - 228 * u ^ 15 + 494 * u ^ 10 + 228 * u ^ 5 + 1
      let T := u ^ 30 + 522 * u ^ 25 - 10005 * u ^ 20 - 10005 * u ^ 10 - 522 * u ^ 5 + 1
      ∃ r s : L, s ≠ 0 ∧ aeval r a = s ^ 2 * (-H / 48) ∧ aeval r b = s ^ 3 * (T / 864)

/-- Simultaneously lifting the two short coefficients in an integral family. -/
def H2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a b : ℚ[X]),
    a.eval 0 = -27 * (W.c₄ : ℚ) → b.eval 0 = -54 * (W.c₆ : ℚ) →
    ∃ (m : ℚ) (F : WeierstrassCurve ℤ[X]), m ≠ 0 ∧ F.map (evalRingHom 0) = W ∧
      a.comp (C m * X) = -27 * F.c₄.map (Int.castRingHom ℚ) ∧
      b.comp (C m * X) = -54 * F.c₆.map (Int.castRingHom ℚ)

/-- Coprimality and the leading form control the integral resultant and degree. -/
def H3 : Prop :=
  ∀ F : WeierstrassCurve ℤ[X],
    let a := -27 * F.c₄.map (Int.castRingHom ℚ)
    let b := -54 * F.c₆.map (Int.castRingHom ℚ)
    IsCoprime a b → a.natDegree ≤ 20 → b.natDegree ≤ 30 →
    4 * a.coeff 20 ^ 3 + 27 * b.coeff 30 ^ 2 ≠ 0 →
    F.Δ.natDegree ≠ 0 ∧ F.c₄.resultant F.Δ ≠ 0

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro family lift inv W hΔ hcop hroot h4 h6
  obtain ⟨a, b, ha, hb, hco, da, db, hinf, hV, r, s, hs, hA, hB⟩ :=
    family W hΔ hcop hroot h4 h6
  obtain ⟨m, F, hm, hF, ea, eb⟩ := lift W a b ha hb
  let q := C m * X
  have da' := dilate_degree a m da
  have db' := dilate_degree b m db
  have hi : 4 * (a.comp q).coeff 20 ^ 3 + 27 * (b.comp q).coeff 30 ^ 2 ≠ 0 := by
    unfold q
    rw [comp_C_mul_X_coeff, comp_C_mul_X_coeff]
    convert mul_ne_zero hinf (pow_ne_zero 60 hm) using 1
    ring
  have hco' : IsCoprime (a.comp q) (b.comp q) := hco.map (compRingHom q)
  have good : F.Δ.natDegree ≠ 0 ∧ F.c₄.resultant F.Δ ≠ 0 := by
    apply inv F
    all_goals simp only [← ea, ← eb]
    · exact hco'
    · exact da'
    · exact db'
    · exact hi
  refine ⟨F, a.comp q, b.comp q, hF, good.1, good.2, da', db', hi, ?_, ?_⟩
  · intro t V
    have eA : (a.comp q).eval (t : ℚ) = -27 * (V.baseChange ℚ).c₄ := by
      change (a.comp (C m * X)).eval _ = _
      rw [ea, eval_mul, eval_neg, eval_ofNat, eval_bridge]
      simp [V, WeierstrassCurve.baseChange, map_c₄]
    have eB : (b.comp q).eval (t : ℚ) = -54 * (V.baseChange ℚ).c₆ := by
      change (b.comp (C m * X)).eval _ = _
      rw [eb, eval_mul, eval_neg, eval_ofNat, eval_bridge]
      simp [V, WeierstrassCurve.baseChange, map_c₆]
    refine ⟨eA, eB, hV (q.eval (t : ℚ)) V ?_ ?_⟩
    · rwa [← eval_comp]
    · rwa [← eval_comp]
  · let L := RatFunc (AlgebraicClosure ℚ)
    have hm' : algebraMap ℚ L m ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr hm
    refine ⟨r / algebraMap ℚ L m, s, hs, ?_, ?_⟩
    · rw [aeval_comp, show q = C m * X from rfl, map_mul, aeval_C, aeval_X, mul_div_cancel₀ _ hm']
      exact hA
    · rw [aeval_comp, show q = C m * X from rfl, map_mul, aeval_C, aeval_X, mul_div_cancel₀ _ hm']
      exact hB

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
