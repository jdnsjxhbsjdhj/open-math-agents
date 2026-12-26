import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Frequency split of the sifted Dirichlet polynomial mean-square bound.

The parent leaf asks, for the sifted function `kept` (MRT Definition 2.1) and its
Dirichlet polynomial `D(t) = sum kept n * n^(-1-it)` over `[X, 2X]`, for a constant
`K` that bounds every dyadic tail `(X/(hT)) * int_{T <= |t| <= 2T} |D|^2` with
`T >= X/h`, such that the low-frequency mean square plus `K` is at most
`A * (exp(-M) M + (log log h / log h)^2 + (log X)^(-1/50))`.
We split the frequencies into three ranges:

* `H1` (low frequencies, MRT core): the mean square of `D` over `|t| <= X/h`.
* `H2` (middle tails, MRT core): the dyadic tails with `X/h <= T <= X`.
* `H3` (far tails, deterministic): for any 1-bounded coefficients and `T >= X`,
  the dyadic tail is at most `C / h`. This is the Montgomery-Vaughan mean value
  theorem: `int_T^{2T} |D|^2 <= sum |a_n|^2 n^(-2) (T + O(n)) << T / X + 1`.

The `main` theorem takes `K = K2 + C / h` and absorbs `C / h` into
`(log log h / log h)^2` with the parent lemma `inv_le_ratio_sq`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open Finset MeasureTheory
open scoped Classical

noncomputable section

/-- Low-frequency mean square of the sifted Dirichlet polynomial. -/
def H1 : Prop :=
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
    (∫ t in (-(X / h))..(X / h), ‖D t‖ ^ 2) ≤
      A * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ))

/-- Middle dyadic tails `X/h <= T <= X` of the sifted Dirichlet polynomial. -/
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
      (∀ T : ℝ, X / h ≤ T → T ≤ X →
        (X / (h * T)) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) +
          ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) ∧
      K ≤ A * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
          1 / Real.log X ^ (1 / 50 : ℝ))

/-- Far dyadic tails `T >= X` for any 1-bounded coefficients (mean value theorem). -/
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X h : ℝ, 1 ≤ X → 10 ≤ h →
    ∀ a : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) →
    let D : ℝ → ℂ := fun t =>
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    ∀ T : ℝ, X ≤ T →
      (X / (h * T)) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) +
        ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ C / h

theorem main : H1 → H2 → H3 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A1, hA1, X1, h1⟩ ⟨A2, hA2, X2, h2⟩ ⟨C, hC, h3⟩
  have hl10 :=
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1.loglog_ten_pos
  unfold OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1.H2
  refine ⟨A1 + A2 + C * (4 / Real.log (Real.log 10) ^ 2),
    add_pos (add_pos hA1 hA2) (mul_pos hC (by positivity)), max (max X1 X2) 10, ?_⟩
  intro X h hX hh hhX f hf1 hmul hf M hM hd kept D
  have hX1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX10 : 10 ≤ X := (le_max_right _ _).trans hX
  have hhp : 0 < h := by linarith
  have hkept : ∀ n, ‖kept n‖ ≤ 1 := by
    intro n
    simp only [kept]
    split_ifs
    · exact hf n
    · simp
  have l1 : (∫ t in (-(X / h))..(X / h), ‖D t‖ ^ 2) ≤
      A1 * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ)) :=
    h1 X h hX1 hh hhX f hf1 hmul hf M hM hd
  obtain ⟨K2, hK2, hK2t, hK2b⟩ : ∃ K : ℝ, 0 ≤ K ∧
      (∀ T : ℝ, X / h ≤ T → T ≤ X →
        (X / (h * T)) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) +
          ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) ∧
      K ≤ A2 * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
          1 / Real.log X ^ (1 / 50 : ℝ)) :=
    h2 X h hX2 hh hhX f hf1 hmul hf M hM hd
  have l3 : ∀ T : ℝ, X ≤ T →
      (X / (h * T)) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) +
        ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ C / h :=
    h3 X h (by linarith) hh kept hkept
  have hCh : 0 ≤ C / h := div_nonneg hC.le hhp.le
  have hinv :=
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1.inv_le_ratio_sq h hh
  have hM0 : 0 ≤ Real.exp (-M) * M := by
    have : (0 : ℝ) ≤ M := by linarith
    positivity
  have hlogXp : 0 < Real.log X := Real.log_pos (by linarith)
  have hS0 : 0 ≤ 1 / Real.log X ^ (1 / 50 : ℝ) :=
    div_nonneg zero_le_one (Real.rpow_nonneg hlogXp.le _)
  have hr0 : 0 ≤ (Real.log (Real.log h) / Real.log h) ^ 2 := sq_nonneg _
  have hc0 : 0 ≤ 4 / Real.log (Real.log 10) ^ 2 := by positivity
  have hCh2 : C / h ≤ C * (4 / Real.log (Real.log 10) ^ 2) *
      (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ)) := by
    have e1 : C / h = C * (1 / h) := by ring
    rw [e1, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    refine hinv.trans ?_
    apply mul_le_mul_of_nonneg_left _ hc0
    linarith
  refine ⟨K2 + C / h, add_nonneg hK2 hCh, ?_, ?_⟩
  · intro T hT
    by_cases hTX : T ≤ X
    · linarith [hK2t T hT hTX]
    · linarith [l3 T (le_of_lt (not_le.mp hTX))]
  · have hE : 0 ≤ Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ) := by linarith
    have key : (∫ t in (-(X / h))..(X / h), ‖D t‖ ^ 2) + (K2 + C / h) ≤
        A1 * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
          1 / Real.log X ^ (1 / 50 : ℝ)) +
        A2 * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
          1 / Real.log X ^ (1 / 50 : ℝ)) +
        C * (4 / Real.log (Real.log 10) ^ 2) *
          (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
            1 / Real.log X ^ (1 / 50 : ℝ)) := by linarith
    refine le_trans key (le_of_eq ?_)
    ring

end
end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
