import OMAStatements.S_quadratic_two_way_capacity_additive_gaussian_noise
import Mathlib.Tactic.NormNum

/-!
A sufficient route to the quadratic optical rate. Credit: @manolosake.

Separate a finite one-pair construction from the coding theorem, channel
degradation and the passage from a dyadic grid to a uniform rate. Aborts
are included in the fidelity. Only the input block in H4 grows with the
dyadic index. The asymptotic coding limit in H3 is taken at fixed noise.
-/

namespace OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R1

open OMA.S_quadratic_two_way_capacity_additive_gaussian_noise

/-- Convert a dyadic block-cost estimate into a uniform capacity bound.
The envelope may be infinite. No continuity is required. -/
def H1 : Prop :=
  ∀ (Q : ℝ → ENNReal) (C : ℝ) (N : ℕ), 0 < C →
    (∀ x y : ℝ, 0 < x → x ≤ y → y < 1 → Q x ≤ Q y) →
    (∀ k : ℕ, N ≤ k → ∃ n : ℕ, 0 < n ∧
      (n : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 ≤ C ∧
      ENNReal.ofReal (1 / (4 * (n : ℝ))) ≤ Q ((1 / 2 : ℝ) ^ k)) →
    ∀ δ : ℝ, 0 < δ → δ < 1 → δ ≤ (1 / 2 : ℝ) ^ N →
      ENNReal.ofReal ((1 / (16 * C)) * δ ^ 2) ≤ Q δ

/-- A cleaner optical channel can simulate a noisier one by local noise. -/
def H2 : Prop :=
  ∀ x y : ℝ, 0 < x → x ≤ y → y < 1 → capacity x ≤ capacity y

/-- Repetition and coding. A deterministic block with joint Bell fidelity
at least 9/10 suffices for one quarter of a reliable pair per block. -/
def H3 : Prop :=
  ∀ (δ : ℝ) (n : ℕ), 0 < δ → δ < 1 → 0 < n →
    (∃ f : Amplitude → ℝ, Protocol (1 - δ) 2 n f ∧ (9 : ℝ) / 10 ≤ f initial) →
    Achievable δ (1 / (4 * (n : ℝ)))

/-- The open construction concerns a single output qubit pair, with no
asymptotic fidelity limit inside a fixed dyadic experiment. -/
def H4 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ k : ℕ, N ≤ k →
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 ≤ C ∧
      ∃ f : Amplitude → ℝ, Protocol (1 - (1 / 2 : ℝ) ^ k) 2 n f ∧
        (9 : ℝ) / 10 ≤ f initial

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.main := by
  intro interpolate degrade code construct
  obtain ⟨C, hC, N, hN, blocks⟩ := construct
  have hr : 0 < (1 / 2 : ℝ) := by norm_num
  have hr' : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨1 / (16 * C), (1 / 2 : ℝ) ^ N, one_div_pos.mpr (mul_pos (by norm_num) hC),
    pow_pos hr N, pow_lt_one₀ hr.le hr' hN.ne', ?_⟩
  intro δ hδ hsmall
  refine interpolate capacity C N hC degrade ?_ δ hδ
    (lt_trans hsmall (pow_lt_one₀ hr.le hr' hN.ne')) hsmall.le
  intro k hk
  obtain ⟨n, hn, cost, pair⟩ := blocks k hk
  refine ⟨n, hn, cost, ?_⟩
  have rate := code _ n (pow_pos hr k)
    (pow_lt_one₀ hr.le hr' (lt_of_lt_of_le hN hk).ne') hn pair
  exact le_sSup ⟨_, rate, rfl⟩

end OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R1
