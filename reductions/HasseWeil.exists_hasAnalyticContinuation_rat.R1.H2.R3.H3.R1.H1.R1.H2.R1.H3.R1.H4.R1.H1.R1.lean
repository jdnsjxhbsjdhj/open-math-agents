import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_EllipticCurve_RubinSilverbergFamily.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_RubinSilverberg_Psi3_eval_ne_zero_of_rsFamily.lean
-- Adapted from Fermat's Last Theorem in Lean 4, copyright 2026 Anthropic, PBC.
-- Apache-2.0. Only a pullback over the function field is used here.

/-!
# Generic irreducibility by pullback to the Klein curve

The parameter can be changed over the algebraic closure. A polynomial root
would evaluate at the new parameter to a rational function. Scaling by the
factor relating the short coefficients would then give a rational root for
the universal Klein curve. The comparison only uses the square and cube of
one element. No choice of its square root is necessary.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1

open Polynomial WeierstrassCurve
open scoped Classical

private lemma short_formula {R : Type} [CommRing R] (A B y : R) :
    (⟨0, 0, 0, A, B⟩ : WeierstrassCurve R).Ψ₃.eval y =
      3 * y ^ 4 + 6 * A * y ^ 2 + 12 * B * y - A ^ 2 := by
  simp [WeierstrassCurve.Ψ₃, b₂, b₄, b₆, b₈]
  ring

private lemma pullback {L : Type} [Field L] [Algebra ℚ L]
    (a b g : ℚ[X]) (r s A B : L) (hs : s ≠ 0)
    (ha : aeval r a = s ^ 2 * A) (hb : aeval r b = s ^ 3 * B)
    (hg : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃.eval g = 0) :
    (⟨0, 0, 0, A, B⟩ : WeierstrassCurve L).Ψ₃.eval (aeval r g / s) = 0 := by
  rw [short_formula] at hg ⊢
  have he := congrArg (aeval r) hg
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, ha, hb] at he
  field_simp
  linear_combination he

/-- A twisted 5-level family. The final equations identify its pullback
along a rational parameter with a twist of the Klein curve. -/
def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0) → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
    ∃ (F : WeierstrassCurve ℤ[X]) (a b : ℚ[X]),
      F.map (evalRingHom 0) = W ∧ F.Δ.natDegree ≠ 0 ∧ F.c₄.resultant F.Δ ≠ 0 ∧
      a.natDegree ≤ 20 ∧ b.natDegree ≤ 30 ∧
      4 * a.coeff 20 ^ 3 + 27 * b.coeff 30 ^ 2 ≠ 0 ∧
      (∀ t : ℤ,
        let V := F.map (evalRingHom t)
        a.eval (t : ℚ) = -27 * (V.baseChange ℚ).c₄ ∧
        b.eval (t : ℚ) = -54 * (V.baseChange ℚ).c₆ ∧
        (V.Δ ≠ 0 →
          let K := AlgebraicClosure ℚ
          let T := fun U : WeierstrassCurve ℤ => AddSubgroup.torsionBy (U.baseChange K).toAffine.Point 5
          ∃ e : T W ≃+ T V, ∀ (σ : K ≃ₐ[ℚ] K) (P Q : T W),
            Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = Q.val →
            Affine.Point.map (W' := V.toAffine) σ.toAlgHom (e P).val = (e Q).val)) ∧
      let L := RatFunc (AlgebraicClosure ℚ)
      let u : L := RatFunc.X
      let H := u ^ 20 - 228 * u ^ 15 + 494 * u ^ 10 + 228 * u ^ 5 + 1
      let T := u ^ 30 + 522 * u ^ 25 - 10005 * u ^ 20 - 10005 * u ^ 10 - 522 * u ^ 5 + 1
      ∃ r s : L, s ≠ 0 ∧ aeval r a = s ^ 2 * (-H / 48) ∧ aeval r b = s ^ 3 * (T / 864)

/-- Exclusion of the exceptional invariants at the starting curve. -/
def H2 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ → W.c₄ ≠ 0 ∧ W.c₆ ≠ 0

/-- The Klein model has no 3-division root in the rational function field. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K],
    let u : RatFunc K := RatFunc.X
    let H := u ^ 20 - 228 * u ^ 15 + 494 * u ^ 10 + 228 * u ^ 5 + 1
    let T := u ^ 30 + 522 * u ^ 25 - 10005 * u ^ 20 - 10005 * u ^ 10 - 522 * u ^ 5 + 1
    ∀ x : RatFunc K, (⟨0, 0, 0, -H / 48, T / 864⟩ : WeierstrassCurve (RatFunc K)).Ψ₃.eval x ≠ 0

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro family nonzero klein W hΔ hcop hroot
  obtain ⟨h4, h6⟩ := nonzero W hΔ hcop
  obtain ⟨F, a, b, hf, hd, hr, ha, hb, htop, hspec, r, s, hs, hA, hB⟩ :=
    family W hΔ hcop hroot h4 h6
  refine ⟨F, a, b, hf, hd, hr, ha, hb, htop, ?_, hspec⟩
  intro g hg
  exact klein (AlgebraicClosure ℚ) (aeval r g / s) (pullback a b g r s _ _ hs hA hB hg)

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
