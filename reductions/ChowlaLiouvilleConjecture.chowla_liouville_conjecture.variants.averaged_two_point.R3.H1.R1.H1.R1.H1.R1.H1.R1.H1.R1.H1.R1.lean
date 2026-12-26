import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sifted short-interval estimate (MRT Theorem A.2 with eta = 1/12): Parseval split.

The parent leaf bounds the mean square of short averages of the sifted function
`kept` (the 1-bounded completely multiplicative `f` restricted to the typical
integers of `[X, 2X]`, MRT Definition 2.1 with `P_1 = (log h)^480`, `Q_1 = h`).
Following Matomaki-Radziwill (Annals 2016, Lemma 14) and
Matomaki-Radziwill-Tao (arXiv:1503.05121, Appendix A) we separate:

* `H1` (deterministic Parseval bound, no arithmetic): for any 1-bounded sequence
  `a` supported in `[X, 2X]` and `10 <= h <= X`, the mean square of the short
  averages is at most `C` times the mean square of the Dirichlet polynomial
  `D(t) = sum a n * n^(-1-it)` over `|t| <= X/h`, plus any bound `K` for the
  dyadic tails `(X/(hT)) * int_{T <= |t| <= 2T} |D(t)|^2` with `T >= X/h`,
  plus the rounding error `1/h`.
* `H2` (arithmetic core): for the sifted function, the Dirichlet polynomial mean
  square over `|t| <= X/h` plus some valid tail bound `K` is at most
  `A * (exp(-M) M + (log log h / log h)^2 + (log X)^(-1/50))`.

The `main` theorem combines them; the rounding error `1/h` is absorbed into
`(log log h / log h)^2` via `log h <= 2 sqrt h`. The sifted function is written
out verbatim from the parent definitions, so the goal matches by unfolding.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset MeasureTheory
open scoped Classical

noncomputable section

/-- Parseval bound for short sums (Matomaki-Radziwill Lemma 14 type). -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X h : ℝ, 10 ≤ h → h ≤ X →
    ∀ a : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) → (∀ n : ℕ, a n ≠ 0 → X ≤ n ∧ (n : ℝ) ≤ 2 * X) →
    let D : ℝ → ℂ := fun t =>
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    ∀ K : ℝ, 0 ≤ K →
    (∀ T : ℝ, X / h ≤ T →
      (X / (h * T)) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) +
        ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) →
    (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a n‖ ^ 2 ≤
      C * ((∫ t in (-(X / h))..(X / h), ‖D t‖ ^ 2) + K + 1 / h)

/-- Dirichlet polynomial mean-square bound for the sifted function (MRT core). -/
def H2 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,
    X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) →
    (∀ n : ℕ, ‖f n‖ ≤ 1) → ∀ M : ℝ, 1 ≤ M →
    (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    let kept : ℕ → ℂ := (fun n : ℕ => @ite ℂ (X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧
        ∀ j : ℕ, 1 ≤ j → (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) →
          ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (if j = 1 then Real.log h ^ (480 : ℕ) else Real.exp ((j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) *
          Real.log (Real.log h ^ (480 : ℕ)))) ≤ p ∧
            (p : ℝ) ≤ (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)))
      (Classical.propDecidable _) (f n) 0)
    let D : ℝ → ℂ := fun t =>
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, kept n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ T : ℝ, X / h ≤ T →
        (X / (h * T)) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) +
          ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) ∧
      (∫ t in (-(X / h))..(X / h), ‖D t‖ ^ 2) + K ≤
        A * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
          1 / Real.log X ^ (1 / 50 : ℝ))

theorem loglog_ten_pos : 0 < Real.log (Real.log 10) := by
  apply Real.log_pos
  have h1 := Real.log_le_log (Real.exp_pos 1)
    (show Real.exp 1 ≤ 10 by linarith [Real.exp_one_lt_d9])
  rw [Real.log_exp] at h1
  have h2 : Real.log 10 ≠ 1 := by
    intro heq
    have : Real.exp (Real.log 10) = Real.exp 1 := by rw [heq]
    rw [Real.exp_log (by norm_num)] at this
    linarith [Real.exp_one_lt_d9]
  exact lt_of_le_of_ne h1 (Ne.symm h2)

theorem inv_le_ratio_sq (h : ℝ) (hh : 10 ≤ h) :
    1 / h ≤ (4 / Real.log (Real.log 10) ^ 2) * (Real.log (Real.log h) / Real.log h) ^ 2 := by
  have hl10 := loglog_ten_pos
  have hp : 0 < h := by linarith
  have hlogh : 0 < Real.log h := Real.log_pos (by linarith)
  have hLL : Real.log (Real.log 10) ≤ Real.log (Real.log h) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hh)
  have hsq : Real.log h ^ 2 ≤ 4 * h := by
    have h1 := Real.log_le_rpow_div (x := h) hp.le (ε := 1 / 2) (by norm_num)
    have h2 : (h ^ (1 / 2 : ℝ)) ^ 2 = h := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sq_sqrt hp.le
    have h3 : 0 ≤ h ^ (1 / 2 : ℝ) := Real.rpow_nonneg hp.le _
    have h4 : Real.log h ≤ 2 * h ^ (1 / 2 : ℝ) := by
      have : h ^ (1 / 2 : ℝ) / (1 / 2) = 2 * h ^ (1 / 2 : ℝ) := by ring
      linarith
    nlinarith
  have key : Real.log (Real.log 10) ^ 2 * Real.log h ^ 2 ≤
      Real.log (Real.log 10) ^ 2 * (4 * h) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hLL2 : Real.log (Real.log 10) ^ 2 ≤ Real.log (Real.log h) ^ 2 :=
    pow_le_pow_left₀ hl10.le hLL 2
  have hm := mul_le_mul_of_nonneg_right hLL2 (show 0 ≤ 4 * h by linarith)
  rw [div_pow, div_mul_div_comm, div_le_div_iff₀ hp (by positivity)]
  nlinarith

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨C, hC, hPar⟩ ⟨A, hA, X₁, hDir⟩
  have hl10 := loglog_ten_pos
  unfold OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1
  refine ⟨C * (A + 4 / Real.log (Real.log 10) ^ 2),
    mul_pos hC (add_pos_of_pos_of_nonneg hA (by positivity)), max 10 X₁, ?_⟩
  intro X h hX hh hhX f hf1 hmul hf M hM hd
  have hX10 : 10 ≤ X := (le_max_left _ _).trans hX
  have hX1 : X₁ ≤ X := (le_max_right _ _).trans hX
  have hlogX : 1 ≤ Real.log X := by
    have h1 := Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ X by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h1
  have hhX' : h ≤ X := by
    have hs0 := Real.sqrt_nonneg (Real.log X)
    have hs2 : Real.sqrt (Real.log X) ^ 2 = Real.log X := Real.sq_sqrt (by linarith)
    have hs1 : 1 ≤ Real.sqrt (Real.log X) := by
      by_contra hlt
      push_neg at hlt
      nlinarith
    have hsl : Real.sqrt (Real.log X) ≤ Real.log X := by nlinarith
    calc h ≤ Real.exp (Real.sqrt (Real.log X)) := hhX
      _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr hsl
      _ = X := Real.exp_log (by linarith)
  have hkept : ∀ n, ‖(fun n : ℕ => @ite ℂ (X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧
        ∀ j : ℕ, 1 ≤ j → (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) →
          ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (if j = 1 then Real.log h ^ (480 : ℕ) else Real.exp ((j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) *
          Real.log (Real.log h ^ (480 : ℕ)))) ≤ p ∧
            (p : ℝ) ≤ (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)))
      (Classical.propDecidable _) (f n) 0) n‖ ≤ 1 := by
    intro n
    dsimp only
    split_ifs
    · exact hf n
    · simp
  have hsupp : ∀ n : ℕ, (fun n : ℕ => @ite ℂ (X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧
        ∀ j : ℕ, 1 ≤ j → (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) →
          ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (if j = 1 then Real.log h ^ (480 : ℕ) else Real.exp ((j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) *
          Real.log (Real.log h ^ (480 : ℕ)))) ≤ p ∧
            (p : ℝ) ≤ (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)))
      (Classical.propDecidable _) (f n) 0) n ≠ 0 → X ≤ n ∧ (n : ℝ) ≤ 2 * X := by
    intro n hn
    dsimp only at hn
    split_ifs at hn with ht
    · exact ⟨ht.1, ht.2.1⟩
    · exact absurd rfl hn
  obtain ⟨K, hK0, hKt, hKb⟩ := hDir X h hX1 hh hhX f hf1 hmul hf M hM hd
  have hP := hPar X h hh hhX' (fun n : ℕ => @ite ℂ (X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧
        ∀ j : ℕ, 1 ≤ j → (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) →
          ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (if j = 1 then Real.log h ^ (480 : ℕ) else Real.exp ((j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) *
          Real.log (Real.log h ^ (480 : ℕ)))) ≤ p ∧
            (p : ℝ) ≤ (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)))
      (Classical.propDecidable _) (f n) 0) hkept hsupp K hK0 hKt
  have hinv := inv_le_ratio_sq h hh
  have hM0 : 0 ≤ Real.exp (-M) * M := by
    have : (0 : ℝ) ≤ M := by linarith
    positivity
  have hlogXp : 0 < Real.log X := by linarith
  have hS0 : 0 ≤ 1 / Real.log X ^ (1 / 50 : ℝ) :=
    div_nonneg zero_le_one (Real.rpow_nonneg hlogXp.le _)
  have hE1 : (Real.log (Real.log h) / Real.log h) ^ 2 ≤ Real.exp (-M) * M +
      (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ) := by
    linarith
  have hc0 : 0 ≤ 4 / Real.log (Real.log 10) ^ 2 := by positivity
  refine le_trans hP ?_
  show _ ≤ C * (A + 4 / Real.log (Real.log 10) ^ 2) *
      (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ))
  calc _ ≤ C * (A * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
          1 / Real.log X ^ (1 / 50 : ℝ)) +
          (4 / Real.log (Real.log 10) ^ 2) * (Real.log (Real.log h) / Real.log h) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hKb hinv) hC.le
    _ ≤ C * (A * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
          1 / Real.log X ^ (1 / 50 : ℝ)) +
          (4 / Real.log (Real.log 10) ^ 2) * (Real.exp (-M) * M +
            (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE1 hc0)) hC.le
    _ = _ := by ring

end
end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
