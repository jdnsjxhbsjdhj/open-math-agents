import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Positive outer range `(1, X/h]`, on the set where the first prime polynomial `Q`
(primes in `[(log h)^480, h]`) has size at most `1 / log h`.

* Trivial range (proved here): if `h < (log h)^480` the first sieve interval
  `[(log h)^480, h]` holds no integer. The `j = 1` sieve condition is active,
  because `h <= exp (sqrt (log X))` is a hypothesis. So no `n` passes the sieve,
  `kept` is identically zero, `D` is identically zero, and the integral is `0`.
  Numerically this covers every `h < e^3978`.
* Nontrivial range `(log h)^480 <= h` (then `log X >= 1.5e7`): split the `t` range at
  `t = log X`.
  - `H1`: `1 < t <= log X` (the range where the non-pretentious bound with `M`
    and Halasz type arguments act).
  - `H2`: `log X < t <= X / h` (the range of the mean value theorem and the
    Ramare factorization through the prime polynomial).

The integrand is nonnegative, so each hypothesis is a direct consequence of the parent
statement; neither is false. `main` glues the two ranges and the trivial case.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Finset MeasureTheory
open scoped Classical

noncomputable section

/-- Nontrivial sieve range, `1 < t <= log X`, on the set where `Q` is small. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,
    X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    Real.log h ^ (480 : ℕ) ≤ h →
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
    let Q : ℝ → ℂ := fun t =>
      ∑ p ∈ (Finset.Icc ⌈Real.log h ^ (480 : ℕ)⌉₊ ⌊h⌋₊).filter Nat.Prime,
        f p * (p : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    (∫ t in (Set.Ioc 1 (X / h) ∩ {t : ℝ | ‖Q t‖ ≤ 1 / Real.log h}) ∩ Set.Iic (Real.log X), ‖D t‖ ^ 2) ≤
      A * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ))

/-- Nontrivial sieve range, `log X < t <= X / h`, on the set where `Q` is small. -/
def H2 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,
    X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    Real.log h ^ (480 : ℕ) ≤ h →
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
    let Q : ℝ → ℂ := fun t =>
      ∑ p ∈ (Finset.Icc ⌈Real.log h ^ (480 : ℕ)⌉₊ ⌊h⌋₊).filter Nat.Prime,
        f p * (p : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    (∫ t in (Set.Ioc 1 (X / h) ∩ {t : ℝ | ‖Q t‖ ≤ 1 / Real.log h}) \ Set.Iic (Real.log X), ‖D t‖ ^ 2) ≤
      A * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ))

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨A1, hA1, X1, h1⟩ ⟨A2, hA2, X2, h2⟩
  refine ⟨A1 + A2, by positivity, max (max X1 X2) 3, ?_⟩
  intro X h hX hh hhX f hf1 hmul hf M hM hd kept D Q
  have hX1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hE : 0 ≤ (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
    have hM0 : 0 ≤ Real.exp (-M) * M := by
      have : (0 : ℝ) ≤ M := by linarith
      positivity
    have hlogXp : 0 < Real.log X := Real.log_pos (by linarith)
    have hS0 : 0 ≤ 1 / Real.log X ^ (1 / 50 : ℝ) :=
      div_nonneg zero_le_one (Real.rpow_nonneg hlogXp.le _)
    have hr0 : 0 ≤ (Real.log (Real.log h) / Real.log h) ^ 2 := sq_nonneg _
    linarith
  by_cases hbig : Real.log h ^ (480 : ℕ) ≤ h
  · have l1 : (∫ t in (Set.Ioc 1 (X / h) ∩ {t : ℝ | ‖Q t‖ ≤ 1 / Real.log h}) ∩ Set.Iic (Real.log X), ‖D t‖ ^ 2) ≤ A1 * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) :=
      h1 X h hX1 hh hhX hbig f hf1 hmul hf M hM hd
    have l2 : (∫ t in (Set.Ioc 1 (X / h) ∩ {t : ℝ | ‖Q t‖ ≤ 1 / Real.log h}) \ Set.Iic (Real.log X), ‖D t‖ ^ 2) ≤ A2 * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) :=
      h2 X h hX2 hh hhX hbig f hf1 hmul hf M hM hd
    have hDc : Continuous fun t : ℝ => ‖D t‖ ^ 2 := by
      apply Continuous.pow
      apply Continuous.norm
      apply OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.cont_poly
      intro n hn
      have hc : ⌈X⌉₊ ≤ n := (Finset.mem_Icc.mp hn).1
      have : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        rw [Nat.ceil_eq_zero] at h0
        linarith)
      omega
    have hI : IntegrableOn (fun t : ℝ => ‖D t‖ ^ 2) (Set.Icc 1 (X / h)) :=
      hDc.integrableOn_Icc
    have hint : IntegrableOn (fun t : ℝ => ‖D t‖ ^ 2) (Set.Ioc 1 (X / h) ∩ {t : ℝ | ‖Q t‖ ≤ 1 / Real.log h}) :=
      hI.mono_set (Set.inter_subset_left.trans Set.Ioc_subset_Icc_self)
    rw [← integral_inter_add_sdiff (measurableSet_Iic (a := Real.log X)) hint]
    have hring : (A1 + A2) * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) = A1 * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) + A2 * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ)) := by ring
    rw [hring]
    linarith
  · have hk : ∀ n : ℕ, kept n = 0 := by
      intro n
      simp only [kept]
      apply if_neg
      rintro ⟨_, _, hj⟩
      obtain ⟨p, _, _, hlo, hhi⟩ := hj 1 le_rfl (by simpa using hhX)
      rw [if_pos rfl] at hlo hhi
      exact hbig (hlo.trans hhi)
    have hD0 : ∀ t : ℝ, ‖D t‖ ^ 2 = 0 := by
      intro t
      simp [D, hk]
    simp only [hD0, integral_zero]
    exact mul_nonneg (by linarith) hE

end
end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
