import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Parseval bound for short sums: rough/smooth split of the counting function.

Write `A y = ∑_{1 ≤ n ≤ y} a n` and `A_< y = ∑_{1 ≤ n < y} a n`, so that the short sum
over `[x, x+h]` is exactly `A (x+h) - A_< x`. Put `δ = h / X` and let
`Sm y = (1/δ) ∫_0^δ e^v A (y e^{-v}) dv` be the box smoothing of `A` at multiplicative
scale `δ` (in the log variable `u = log y` it is `e^u (B * ρ_δ)(u)` with
`B u = e^{-u} A (e^u)` and `ρ_δ` the normalized box on `[0, δ]`). Then

  `A (x+h) - A_< x = (A - Sm)(x+h) - (A_< - Sm)(x) + (Sm (x+h) - Sm x)`.

The Fourier transform of `B` is `D(2πξ)/(1+2πiξ)`, so by Plancherel in `u = log y`:

* `H1`, `H2` (rough parts): the transform of `B - B * ρ_δ` is
  `D(2πξ) (1 - ρ̂(δξ)) / (1+2πiξ)`, bounded by `δ |D|` for `|t| ≤ X/h` and by `|D|/|t|`
  beyond; dyadic summation of the tail hypothesis gives `C (∫_{|t| ≤ X/h} |D|² + K)`.
* `H3` (smooth part): `Sm (x+h) - Sm x = ∫_x^{x+h} Sm'`, and `Sm' (e^u)` has transform
  `D(2πξ) ρ̂(δξ)`, with `|ρ̂(η)| ≤ min(1, 1/(π|η|))`; Cauchy-Schwarz and the same dyadic
  summation give the same bound.

`main` combines them with `‖u - v + w‖² ≤ 3 (‖u‖² + ‖v‖² + ‖w‖²)`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Finset MeasureTheory

noncomputable section

/-- Rough part at the upper endpoint `x + h`: `(A - Sm)(x + h) / h`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X h : ℝ, 10 ≤ h → h ≤ X →
    ∀ a : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) → (∀ n : ℕ, a n ≠ 0 → X ≤ n ∧ (n : ℝ) ≤ 2 * X) →
    let D : ℝ → ℂ := fun t =>
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    ∀ K : ℝ, 0 ≤ K →
    (∀ T : ℝ, X / h ≤ T →
      (X / (h * T)) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) +
        ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) →
    IntervalIntegrable (fun x : ℝ => ‖(1 / (h : ℂ)) * ((∑ n ∈ Finset.Icc 1 ⌊(x + h)⌋₊, a n) - (((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊(x + h) * Real.exp (-v)⌋₊, a n))‖ ^ 2) volume X (2 * X) ∧
    (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ((∑ n ∈ Finset.Icc 1 ⌊(x + h)⌋₊, a n) - (((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊(x + h) * Real.exp (-v)⌋₊, a n))‖ ^ 2 ≤
      C * ((∫ t in (-(X / h))..(X / h), ‖D t‖ ^ 2) + K)

/-- Rough part at the lower endpoint `x`: `(A_< - Sm)(x) / h`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X h : ℝ, 10 ≤ h → h ≤ X →
    ∀ a : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) → (∀ n : ℕ, a n ≠ 0 → X ≤ n ∧ (n : ℝ) ≤ 2 * X) →
    let D : ℝ → ℂ := fun t =>
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    ∀ K : ℝ, 0 ≤ K →
    (∀ T : ℝ, X / h ≤ T →
      (X / (h * T)) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) +
        ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) →
    IntervalIntegrable (fun x : ℝ => ‖(1 / (h : ℂ)) * ((∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n) - (((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊x * Real.exp (-v)⌋₊, a n))‖ ^ 2) volume X (2 * X) ∧
    (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ((∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n) - (((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊x * Real.exp (-v)⌋₊, a n))‖ ^ 2 ≤
      C * ((∫ t in (-(X / h))..(X / h), ‖D t‖ ^ 2) + K)

/-- Smooth part: `(Sm (x + h) - Sm x) / h`. -/
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X h : ℝ, 10 ≤ h → h ≤ X →
    ∀ a : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) → (∀ n : ℕ, a n ≠ 0 → X ≤ n ∧ (n : ℝ) ≤ 2 * X) →
    let D : ℝ → ℂ := fun t =>
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    ∀ K : ℝ, 0 ≤ K →
    (∀ T : ℝ, X / h ≤ T →
      (X / (h * T)) * ((∫ t in T..(2 * T), ‖D t‖ ^ 2) +
        ∫ t in (-(2 * T))..(-T), ‖D t‖ ^ 2) ≤ K) →
    IntervalIntegrable (fun x : ℝ => ‖(1 / (h : ℂ)) * ((((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊(x + h) * Real.exp (-v)⌋₊, a n) - (((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊x * Real.exp (-v)⌋₊, a n))‖ ^ 2) volume X (2 * X) ∧
    (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ((((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊(x + h) * Real.exp (-v)⌋₊, a n) - (((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊x * Real.exp (-v)⌋₊, a n))‖ ^ 2 ≤
      C * ((∫ t in (-(X / h))..(X / h), ‖D t‖ ^ 2) + K)

theorem short_sum_eq (a : ℕ → ℂ) (x h : ℝ) (hx : 0 < x) (hh : 10 ≤ h) :
    ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a n = (∑ n ∈ Finset.Icc 1 ⌊(x + h)⌋₊, a n) - (∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n) := by
  have h1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
  have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
  have h3 : x + h < (⌊x + h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h4 : ⌈x⌉₊ ≤ ⌊x + h⌋₊ + 1 := by
    have : (⌈x⌉₊ : ℝ) ≤ (⌊x + h⌋₊ : ℝ) + 1 := by linarith
    exact_mod_cast this
  have hA : Finset.Icc 1 ⌊x + h⌋₊ = Finset.Ico 1 (⌊x + h⌋₊ + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hB : Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊ = Finset.Ico ⌈x⌉₊ (⌊x + h⌋₊ + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hA, hB, ← Finset.sum_Ico_consecutive _ h1 h4]
  ring

theorem norm_sq_three (u v w : ℂ) :
    ‖u - v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h1 : ‖u - v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by
    calc ‖u - v + w‖ ≤ ‖u - v‖ + ‖w‖ := norm_add_le _ _
      _ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by linarith [norm_sub_le u v]
  have h0 : 0 ≤ ‖u - v + w‖ := norm_nonneg _
  have h2 : ‖u - v + w‖ ^ 2 ≤ (‖u‖ + ‖v‖ + ‖w‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ - ‖w‖), sq_nonneg (‖v‖ - ‖w‖)]

theorem main : H1 → H2 → H3 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨C1, hC1, h1⟩ ⟨C2, hC2, h2⟩ ⟨C3, hC3, h3⟩
  unfold OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1
  refine ⟨3 * (C1 + C2 + C3), by positivity, ?_⟩
  intro X h hh hhX a ha hsupp
  intro D K hK hT
  obtain ⟨i1, b1⟩ := h1 X h hh hhX a ha hsupp K hK hT
  obtain ⟨i2, b2⟩ := h2 X h hh hhX a ha hsupp K hK hT
  obtain ⟨i3, b3⟩ := h3 X h hh hhX a ha hsupp K hK hT
  set F1 : ℝ → ℂ := fun x => (1 / (h : ℂ)) * ((∑ n ∈ Finset.Icc 1 ⌊(x + h)⌋₊, a n) - (((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊(x + h) * Real.exp (-v)⌋₊, a n)) with hF1
  set F2 : ℝ → ℂ := fun x => (1 / (h : ℂ)) * ((∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n) - (((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊x * Real.exp (-v)⌋₊, a n)) with hF2
  set F3 : ℝ → ℂ := fun x => (1 / (h : ℂ)) * ((((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊(x + h) * Real.exp (-v)⌋₊, a n) - (((X / h : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(h / X), (Real.exp v : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊x * Real.exp (-v)⌋₊, a n)) with hF3
  set L : ℝ := ∫ t in (-(X / h))..(X / h), ‖D t‖ ^ 2 with hL
  have j1 : IntervalIntegrable (fun x => ‖F1 x‖ ^ 2) volume X (2 * X) := i1
  have c1 : (1 / X) * ∫ x in X..(2 * X), ‖F1 x‖ ^ 2 ≤ C1 * (L + K) := b1
  have j2 : IntervalIntegrable (fun x => ‖F2 x‖ ^ 2) volume X (2 * X) := i2
  have c2 : (1 / X) * ∫ x in X..(2 * X), ‖F2 x‖ ^ 2 ≤ C2 * (L + K) := b2
  have j3 : IntervalIntegrable (fun x => ‖F3 x‖ ^ 2) volume X (2 * X) := i3
  have c3 : (1 / X) * ∫ x in X..(2 * X), ‖F3 x‖ ^ 2 ≤ C3 * (L + K) := b3
  have hXpos : 0 < X := by linarith
  have hXX : X ≤ 2 * X := by linarith
  have hhpos : 0 < h := by linarith
  have hLnn : 0 ≤ L := by
    apply intervalIntegral.integral_nonneg
    · have : 0 ≤ X / h := div_nonneg hXpos.le hhpos.le
      linarith
    · intro t _; positivity
  have hpt : ∀ x ∈ Set.Ioc X (2 * X),
      ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a n‖ ^ 2 ≤
        3 * (‖F1 x‖ ^ 2 + ‖F2 x‖ ^ 2 + ‖F3 x‖ ^ 2) := by
    intro x hx
    have hx0 : 0 < x := hXpos.trans hx.1
    rw [short_sum_eq a x h hx0 hh]
    have he : (1 / (h : ℂ)) * ((∑ n ∈ Finset.Icc 1 ⌊(x + h)⌋₊, a n) - (∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n)) = F1 x - F2 x + F3 x := by
      simp only [hF1, hF2, hF3]; ring
    rw [he]
    exact norm_sq_three _ _ _
  have iS : IntervalIntegrable (fun x => 3 * (‖F1 x‖ ^ 2 + ‖F2 x‖ ^ 2 + ‖F3 x‖ ^ 2))
      volume X (2 * X) := ((j1.add j2).add j3).const_mul 3
  have hmono : (∫ x in X..(2 * X),
      ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a n‖ ^ 2) ≤
      ∫ x in X..(2 * X), 3 * (‖F1 x‖ ^ 2 + ‖F2 x‖ ^ 2 + ‖F3 x‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le hXX, intervalIntegral.integral_of_le hXX]
    apply MeasureTheory.integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun x => by positivity)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hXX).mp iS
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioc X (2 * X)) measurableSet_Ioc]
        with x hx
      exact hpt x hx
  have hsplit : (∫ x in X..(2 * X), 3 * (‖F1 x‖ ^ 2 + ‖F2 x‖ ^ 2 + ‖F3 x‖ ^ 2)) =
      3 * ((∫ x in X..(2 * X), ‖F1 x‖ ^ 2) + (∫ x in X..(2 * X), ‖F2 x‖ ^ 2) +
        ∫ x in X..(2 * X), ‖F3 x‖ ^ 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (j1.add j2) j3,
      intervalIntegral.integral_add j1 j2]
  have hXinv : 0 ≤ 1 / X := by positivity
  have hfin : (1 / X) * ∫ x in X..(2 * X),
      ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a n‖ ^ 2 ≤
      3 * (C1 + C2 + C3) * (L + K) := by
    calc _ ≤ (1 / X) * ∫ x in X..(2 * X), 3 * (‖F1 x‖ ^ 2 + ‖F2 x‖ ^ 2 + ‖F3 x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmono hXinv
      _ = 3 * ((1 / X) * (∫ x in X..(2 * X), ‖F1 x‖ ^ 2) +
            (1 / X) * (∫ x in X..(2 * X), ‖F2 x‖ ^ 2) +
            (1 / X) * ∫ x in X..(2 * X), ‖F3 x‖ ^ 2) := by rw [hsplit]; ring
      _ ≤ 3 * (C1 * (L + K) + C2 * (L + K) + C3 * (L + K)) := by
          linarith [c1, c2, c3]
      _ = 3 * (C1 + C2 + C3) * (L + K) := by ring
  have hh' : 0 ≤ 1 / h := by positivity
  calc _ ≤ 3 * (C1 + C2 + C3) * (L + K) := hfin
    _ ≤ 3 * (C1 + C2 + C3) * (L + K + 1 / h) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end
end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
