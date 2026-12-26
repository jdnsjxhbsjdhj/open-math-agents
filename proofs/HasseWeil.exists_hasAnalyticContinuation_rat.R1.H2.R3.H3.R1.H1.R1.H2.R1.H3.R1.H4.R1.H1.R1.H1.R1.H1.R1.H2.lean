import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_EllipticCurve_RubinSilverbergFamily.lean
-- Klein forms adapted from Fermat's Last Theorem in Lean 4, copyright 2026
-- Anthropic, PBC. Apache-2.0. The family is written in homogeneous coordinates.

/-!
# Inverting the pencil

An invertible matrix gives two linear polynomials whose ratio can be
made the transcendental generator. Their common scale appears to powers
twenty and thirty in the two forms, so its tenth power is a twist factor.
-/

open Polynomial

private theorem parameter {K : Type} [Field K] (a b c d : K) (h : a * d - b * c ≠ 0) :
    let ι := algebraMap K (RatFunc K)
    ∃ r : RatFunc K, ι c + ι d * r ≠ 0 ∧ ι a + ι b * r = RatFunc.X * (ι c + ι d * r) := by
  intro ι
  let u := (RatFunc.X : RatFunc K)
  have hden : ι b - u * ι d ≠ 0 := by
    intro hz
    have he : C b - X * C d = (0 : K[X]) := by
      apply IsFractionRing.injective K[X] (RatFunc K)
      rw [map_sub, map_mul, map_zero]
      exact hz
    have hb := congrArg (fun f : K[X] => f.coeff 0) he
    have hd := congrArg (fun f : K[X] => f.coeff 1) he
    simp at hb hd
    exact h (by rw [hb, hd]; ring)
  let r := (u * ι c - ι a) / (ι b - u * ι d)
  refine ⟨r, ?_, ?_⟩
  · intro hy
    apply h
    apply ι.injective
    rw [map_sub, map_mul, map_mul, map_zero]
    have hr : r * (ι b - u * ι d) = u * ι c - ι a := div_mul_cancel₀ _ hden
    linear_combination ι d * hr - (ι b - u * ι d) * hy
  · change ι a + ι b * r = u * (ι c + ι d * r)
    unfold r
    field_simp
    ring

private lemma h_scale {K : Type} [Field K] [CharZero K] (u y : K) :
    (-1 / 48 : K) * ((u * y) ^ 20 - 228 * (u * y) ^ 15 * y ^ 5 +
      494 * (u * y) ^ 10 * y ^ 10 + 228 * (u * y) ^ 5 * y ^ 15 + y ^ 20) =
      (y ^ 10) ^ 2 * (-(u ^ 20 - 228 * u ^ 15 + 494 * u ^ 10 + 228 * u ^ 5 + 1) / 48) := by
  ring

private lemma t_scale {K : Type} [Field K] [CharZero K] (u y : K) :
    (1 / 864 : K) * ((u * y) ^ 30 + 522 * (u * y) ^ 25 * y ^ 5 -
      10005 * (u * y) ^ 20 * y ^ 10 - 10005 * (u * y) ^ 10 * y ^ 20 -
      522 * (u * y) ^ 5 * y ^ 25 + y ^ 30) =
      (y ^ 10) ^ 3 * ((u ^ 30 + 522 * u ^ 25 - 10005 * u ^ 20 -
        10005 * u ^ 10 - 522 * u ^ 5 + 1) / 864) := by
  ring

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro a b hp
  obtain ⟨α, β, γ, δ, hd, ha, hb⟩ := hp
  let K := AlgebraicClosure ℚ
  let ι := algebraMap K (RatFunc K)
  obtain ⟨r, hy, hn⟩ := parameter α β γ δ hd
  refine ⟨r, (ι γ + ι δ * r) ^ 10, pow_ne_zero _ hy, ?_, ?_⟩
  · have h := congrArg (aeval r) ha
    simp only [aeval_map_algebraMap, map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_C,
      aeval_X, map_div₀, map_neg, map_one, hn] at h
    exact h.trans (h_scale RatFunc.X (ι γ + ι δ * r))
  · have h := congrArg (aeval r) hb
    simp only [aeval_map_algebraMap, map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_C,
      aeval_X, map_div₀, map_neg, map_one, hn] at h
    exact h.trans (t_scale RatFunc.X (ι γ + ι δ * r))
