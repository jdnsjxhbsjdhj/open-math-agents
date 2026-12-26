import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

-- Credit: @bigdegenenergy

/-!
Hecke-Mellin reduction for holomorphic continuation of the Rankin-Selberg L-series
`L(s, Delta x Sym^(2m - 1) Delta)` (`m >= 2`) to `Re(s) > 11 * m + 1`.

For each `m >= 2`, consider the Laplace-theta exponential series
`Phi_m(t) = ∑' n : ℕ, b_m(n) * exp (-n * t)` for `t > 0`, where `b_m(n)` are the Dirichlet
coefficients of `L(s, Delta x Sym^(2m - 1) Delta)`.

We split holomorphic continuation of `L(s, Delta x Sym^(2m - 1) Delta)` to `Re(s) > 11 * m + 1`
into two logically independent hypotheses:
* `H1`: unconditional continuity of `Phi_m` on `(0, infinity)`, exponential tail decay
  `‖Phi_m(t)‖ <= C * exp (-t / 2)` for `t >= 1`, and the right-half-plane Mellin identity
  `Gamma(s) * LSeries (b m) s = ∫ t in Ioi 0, t ^ (s - 1) * Phi_m(t)`.
* `H2`: small-`t` growth bound `‖Phi_m(t)‖ <= C * t ^ (-(11 * m + 1 + ε))` on `(0, 1]` for every
  `ε > 0`.

Using Mathlib's `mellin_differentiableAt_of_isBigO_rpow_exp`, `H1` and `H2` imply that
`G_m(s) = mellin Phi_m s / Gamma(s)` is holomorphic on `Re(s) > 11 * m + 1` and agrees with
`LSeries (b m)` on a right half-plane.
-/

namespace OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

open Complex Filter Asymptotics MeasureTheory Set
open scoped Topology

/-- Unconditional continuity on `(0, infinity)`, exponential decay at infinity, and Mellin
representation of the Laplace-theta series associated with `L(s, Delta x Sym^(2m - 1) Delta)`. -/
def H1 : Prop :=
  let α : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩
  let β : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩
  let b : ℕ → ℕ → ℂ := fun m n =>
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors,
      (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range (2 * m),
        PowerSeries.mk fun k =>
          (α p ^ i * β p ^ (1 - i) * α p ^ j * β p ^ (2 * m - 1 - j)) ^ k).coeff
        (n.factorization p)
  ∀ m : ℕ, 2 ≤ m →
    let Φ : ℝ → ℂ := fun t => ∑' n : ℕ, b m n * Complex.exp (-((n : ℂ) * (t : ℂ)))
    ContinuousOn Φ (Set.Ioi 0) ∧
    (∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ‖Φ t‖ ≤ C * Real.exp (-t / 2)) ∧
    ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re →
      Complex.Gamma s * LSeries (b m) s =
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Φ t

/-- Small-`t` bound for the Laplace-theta series associated with
`L(s, Delta x Sym^(2m - 1) Delta)` (`m >= 2`) on `(0, 1]`. -/
def H2 : Prop :=
  let α : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩
  let β : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩
  let b : ℕ → ℕ → ℂ := fun m n =>
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors,
      (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range (2 * m),
        PowerSeries.mk fun k =>
          (α p ^ i * β p ^ (1 - i) * α p ^ j * β p ^ (2 * m - 1 - j)) ^ k).coeff
        (n.factorization p)
  ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖∑' n : ℕ, b m n * Complex.exp (-((n : ℂ) * (t : ℂ)))‖ ≤
        C * t ^ (-(11 * (m : ℝ) + 1 + ε))

private lemma differentiableAt_Gamma_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gamma s := by
  refine Complex.differentiableAt_Gamma s fun k hk => ?_
  have hre := congrArg Complex.re hk
  simp only [Complex.neg_re, Complex.natCast_re] at hre
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

theorem main :
    H1 → H2 → OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  let α : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩
  let β : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩
  let b : ℕ → ℕ → ℂ := fun m n =>
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors,
      (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range (2 * m),
        PowerSeries.mk fun k =>
          (α p ^ i * β p ^ (1 - i) * α p ^ j * β p ^ (2 * m - 1 - j)) ^ k).coeff
        (n.factorization p)
  let Φ : ℝ → ℂ := fun t => ∑' n : ℕ, b m n * Complex.exp (-((n : ℂ) * (t : ℂ)))
  obtain ⟨hΦ_cont, ⟨C_top, hΦ_top⟩, ⟨σ₀, hMellin⟩⟩ := h1 m hm
  have hfc : LocallyIntegrableOn Φ (Set.Ioi 0) :=
    hΦ_cont.locallyIntegrableOn measurableSet_Ioi
  have hf_top : Φ =O[atTop] fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨max C_top 0, (eventually_ge_atTop (1 : ℝ)).mono fun t ht => ?_⟩
    have hexp_eq : -(1 / 2 : ℝ) * t = -t / 2 := by ring
    rw [hexp_eq, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (hΦ_top t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  let G : ℂ → ℂ := fun s => mellin Φ s / Complex.Gamma s
  refine ⟨G, ?_, ?_⟩
  · intro s hs
    have hs_re : (11 * (m : ℝ) + 1 : ℝ) < s.re := hs
    have hs_pos : 0 < s.re := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    set ε : ℝ := (s.re - (11 * (m : ℝ) + 1)) / 2
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    set B : ℝ := 11 * (m : ℝ) + 1 + ε
    have hB_lt : B < s.re := by dsimp [B, ε]; linarith
    obtain ⟨C_bot, hΦ_bot⟩ := h2 m hm ε hε_pos
    have hf_bot : Φ =O[𝓝[>] (0 : ℝ)] fun t : ℝ => t ^ (-B) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨max C_bot 0, Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun t ht => ?_⟩
      change ‖Φ t‖ ≤ max C_bot 0 * ‖t ^ (-B)‖
      have hpow_nn : 0 ≤ t ^ (-B) := Real.rpow_nonneg ht.1.le _
      rw [Real.norm_of_nonneg hpow_nn]
      exact (hΦ_bot t ht.1 ht.2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nn)
    have hM_diff : DifferentiableAt ℂ (mellin Φ) s :=
      mellin_differentiableAt_of_isBigO_rpow_exp (a := (1 / 2 : ℝ)) (b := B)
        (by norm_num) hfc hf_top hf_bot hB_lt
    have hG_diff : DifferentiableAt ℂ Complex.Gamma s := differentiableAt_Gamma_of_re_pos hs_pos
    have hG_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs_pos
    exact (hM_diff.div hG_diff hG_ne).differentiableWithinAt
  · refine ⟨max σ₀ 0, fun s hs => ?_⟩
    have hs_σ : σ₀ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have hs_pos : 0 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    have hG_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs_pos
    have hm_eq : mellin Φ s = Complex.Gamma s * LSeries (b m) s := by
      rw [mellin, hMellin s hs_σ]
      rfl
    dsimp [G]
    rw [hm_eq, mul_div_cancel_left₀ _ hG_ne]

end OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
