import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2_H1_R1
import Mathlib

/-!
# Maynard–Tao / Merikoski 9-block smooth variational test function (`Erdos5...merikoski_bounded_gaps...H1`)

We construct an explicit `C^∞`, nonnegative, symmetric test function
`F(t) = χ(∑ i, t i) * ∏ i, g(t i)` on `Fin k → ℝ` with `k = 9 * (K' + 1)`, where
- `g(x) = ψ(x) / √(1 + (A x)^2)` with smooth cutoff `ψ` equal to `1` on `[0, T/2]` and `0` on `[T, ∞)`,
- `χ(s)` is a smooth cutoff equal to `1` on `(-∞, 4/5]` and `0` on `[1, ∞)`,
- `R = exp(10^6)`, `K' = ⌈R⌉₊`, `A = 400 * k * 1000001`, `T = R / A`.

Elementary 1D FTC bounds give `m₀ ∈ [1/(2A), 2/A]`, `a ≥ 999999/(2A)`, `m₁ ≤ 1000001/A^2`.
A one-line Markov tail bound on `∑ t_i` yields `0.99 m₀^k ≤ I ≤ m₀^k`,
`0.99 a^2 m₀^(k-1) ≤ J`, and `K ≤ a^4 m₀^(k-2)`. Setting `θ = 9 / (4 λ)` with `λ = k a^2 / m₀ ≥ 300`
gives `θ (k J / I) - 9 ((K'+1)K'/2) (θ^2 / (1/4 - θ)) (K / I) > 1`.
-/

open MeasureTheory Filter Finset Real
open scoped Topology BigOperators

namespace OMA.P_Merikoski_H1

noncomputable section

private def R₀ : ℝ := Real.exp 1000000

private def K'₀ : ℕ := ⌈R₀⌉₊

private abbrev k₀ : ℕ := 9 * (K'₀ + 1)

private def A₀ : ℝ := 400 * (k₀ : ℝ) * 1000001

private def T₀ : ℝ := R₀ / A₀

private abbrev μ₀ : Measure ℝ := volume.restrict (Set.Ici (0 : ℝ))

private instance : SigmaFinite μ₀ :=
  inferInstanceAs (SigmaFinite (volume.restrict (Set.Ici (0 : ℝ))))

private abbrev μpi (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => μ₀)

private lemma two_le_R₀ : (2 : ℝ) ≤ R₀ := by
  have h := Real.add_one_le_exp (1000000 : ℝ)
  dsimp only [R₀]
  linarith

private lemma R₀_pos : 0 < R₀ := Real.exp_pos _

private lemma log_R₀ : Real.log R₀ = 1000000 := Real.log_exp 1000000

private lemma log_R₀_div_two : (999999 : ℝ) ≤ Real.log (R₀ / 2) := by
  rw [Real.log_div R₀_pos.ne' (by norm_num), log_R₀]
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (by norm_num)
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  linarith

private lemma nine_R₀_le_k₀ : 9 * R₀ ≤ (k₀ : ℝ) := by
  have h1 : R₀ ≤ (K'₀ : ℝ) := Nat.le_ceil R₀
  dsimp only [k₀]
  push_cast
  linarith

private lemma k₀_pos : (0 : ℝ) < (k₀ : ℝ) := by
  have := nine_R₀_le_k₀
  have := R₀_pos
  linarith

private lemma A₀_pos : 0 < A₀ := by
  dsimp only [A₀]
  have := k₀_pos
  positivity

private lemma T₀_pos : 0 < T₀ := div_pos R₀_pos A₀_pos

private lemma inv_A₀_le_half_T₀ : 1 / A₀ ≤ T₀ / 2 := by
  dsimp only [T₀]
  have hA := A₀_pos
  rw [div_div, div_le_div_iff₀ hA (by positivity)]
  have := two_le_R₀
  nlinarith

private lemma inv_A₀_le_T₀ : 1 / A₀ ≤ T₀ := by
  have := inv_A₀_le_half_T₀
  have := T₀_pos
  linarith

private lemma T₀_le_one_div_twenty : T₀ ≤ 1 / 20 := by
  dsimp only [T₀, A₀]
  have hk := k₀_pos
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1 := nine_R₀_le_k₀
  have h2 := R₀_pos
  nlinarith

private def ψ (x : ℝ) : ℝ := Real.smoothTransition ((T₀ - x) / (T₀ / 2))

private def g (x : ℝ) : ℝ := ψ x / Real.sqrt (1 + (A₀ * x) ^ 2)

private def χ (s : ℝ) : ℝ := Real.smoothTransition ((1 - s) / (1 / 5))

private def F (t : Fin k₀ → ℝ) : ℝ := χ (∑ i : Fin k₀, t i) * ∏ i : Fin k₀, g (t i)

private lemma contDiff_ψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
  unfold ψ
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

private lemma ψ_nonneg (x : ℝ) : 0 ≤ ψ x := Real.smoothTransition.nonneg _

private lemma ψ_le_one (x : ℝ) : ψ x ≤ 1 := Real.smoothTransition.le_one _

private lemma ψ_eq_one {x : ℝ} (hx : x ≤ T₀ / 2) : ψ x = 1 := by
  dsimp only [ψ]
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (half_pos T₀_pos)]
  linarith

private lemma ψ_eq_zero {x : ℝ} (hx : T₀ ≤ x) : ψ x = 0 := by
  dsimp only [ψ]
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos T₀_pos).le

private lemma contDiff_g : ContDiff ℝ (⊤ : ℕ∞) g := by
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => 1 + (A₀ * x) ^ 2) :=
    contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2)
  have hne : ∀ x : ℝ, 1 + (A₀ * x) ^ 2 ≠ 0 := fun x => by positivity
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.sqrt (1 + (A₀ * x) ^ 2)) :=
    hden.sqrt hne
  have hsqrt_ne : ∀ x : ℝ, Real.sqrt (1 + (A₀ * x) ^ 2) ≠ 0 :=
    fun x => (Real.sqrt_pos.mpr (by positivity)).ne'
  exact contDiff_ψ.div hsqrt hsqrt_ne

private lemma continuous_g : Continuous g := contDiff_g.continuous

private lemma g_nonneg (x : ℝ) : 0 ≤ g x :=
  div_nonneg (ψ_nonneg x) (Real.sqrt_nonneg _)

private lemma g_eq_zero {x : ℝ} (hx : T₀ ≤ x) : g x = 0 := by
  simp [g, ψ_eq_zero hx]

private lemma g_sq (x : ℝ) : (g x) ^ 2 = (ψ x) ^ 2 / (1 + (A₀ * x) ^ 2) := by
  dsimp only [g]
  rw [div_pow, Real.sq_sqrt (by positivity)]

private lemma contDiff_χ : ContDiff ℝ (⊤ : ℕ∞) χ := by
  unfold χ
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

private lemma χ_nonneg (s : ℝ) : 0 ≤ χ s := Real.smoothTransition.nonneg _

private lemma χ_le_one (s : ℝ) : χ s ≤ 1 := Real.smoothTransition.le_one _

private lemma χ_eq_one {s : ℝ} (hs : s ≤ 4 / 5) : χ s = 1 := by
  dsimp only [χ]
  apply Real.smoothTransition.one_of_one_le
  linarith

private lemma χ_eq_zero {s : ℝ} (hs : 1 ≤ s) : χ s = 0 := by
  dsimp only [χ]
  apply Real.smoothTransition.zero_of_nonpos
  linarith

private lemma contDiff_F : ContDiff ℝ (⊤ : ℕ∞) F := by
  have hsum : ContDiff ℝ (⊤ : ℕ∞) (fun t : Fin k₀ → ℝ => ∑ i : Fin k₀, t i) :=
    ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i
  have hprod : ContDiff ℝ (⊤ : ℕ∞) (fun t : Fin k₀ → ℝ => ∏ i : Fin k₀, g (t i)) := by
    have hgen : ∀ s : Finset (Fin k₀),
        ContDiff ℝ (⊤ : ℕ∞) (fun t : Fin k₀ → ℝ => ∏ i ∈ s, g (t i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        exact contDiff_const
      | @insert a s ha ih =>
        have heq : (fun t : Fin k₀ → ℝ => ∏ i ∈ insert a s, g (t i)) =
            fun t => g (t a) * ∏ i ∈ s, g (t i) := by
          ext t; exact Finset.prod_insert ha
        rw [heq]
        exact (contDiff_g.comp (contDiff_apply ℝ ℝ a)).mul ih
    exact hgen Finset.univ
  exact (contDiff_χ.comp hsum).mul hprod

private lemma continuous_F : Continuous F := contDiff_F.continuous

private lemma F_nonneg (t : Fin k₀ → ℝ) : 0 ≤ F t :=
  mul_nonneg (χ_nonneg _) (Finset.prod_nonneg fun _ _ => g_nonneg _)

private lemma F_le_prod (t : Fin k₀ → ℝ) : F t ≤ ∏ i : Fin k₀, g (t i) := by
  dsimp only [F]
  have hp : 0 ≤ ∏ i : Fin k₀, g (t i) := Finset.prod_nonneg fun _ _ => g_nonneg _
  nlinarith [χ_le_one (∑ i : Fin k₀, t i)]

private lemma F_perm (σ : Equiv.Perm (Fin k₀)) (t : Fin k₀ → ℝ) : F (t ∘ σ) = F t := by
  dsimp only [F]
  congr 1
  · congr 1
    exact Equiv.sum_comp σ t
  · exact Equiv.prod_comp σ (fun i => g (t i))

private lemma F_eq_zero_of_sum_ge_one (t : Fin k₀ → ℝ) (hs : 1 ≤ ∑ i : Fin k₀, t i) : F t = 0 := by
  simp [F, χ_eq_zero hs]

private lemma integrable_of_continuous_zero_ge_T {h : ℝ → ℝ}
    (hc : Continuous h) (hz : ∀ x, T₀ ≤ x → h x = 0) :
    Integrable h μ₀ := by
  have hIcc : IntegrableOn h (Set.Icc 0 T₀) volume := hc.continuousOn.integrableOn_Icc
  have heq : Set.EqOn h ((Set.Icc 0 T₀).indicator h) (Set.Ici (0 : ℝ)) := by
    intro x hx
    by_cases hxT : x ≤ T₀
    · have hmem : x ∈ Set.Icc (0 : ℝ) T₀ := ⟨hx, hxT⟩
      rw [Set.indicator_of_mem hmem]
    · push Not at hxT
      rw [Set.indicator_of_notMem (fun h => hxT.not_ge h.2), hz x hxT.le]
  have hind : IntegrableOn ((Set.Icc 0 T₀).indicator h) (Set.Ici (0 : ℝ)) volume :=
    (hIcc.integrable_indicator measurableSet_Icc).integrableOn
  exact hind.congr_fun heq.symm measurableSet_Ici

private lemma integral_μ₀_eq_intervalIntegral {h : ℝ → ℝ}
    (hz : ∀ x, T₀ ≤ x → h x = 0) :
    ∫ s, h s ∂μ₀ = ∫ s in (0 : ℝ)..T₀, h s := by
  rw [intervalIntegral.integral_of_le T₀_pos.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  dsimp only [μ₀]
  have heq : (Set.Ici (0 : ℝ)).indicator h = (Set.Icc (0 : ℝ) T₀).indicator h := by
    ext x
    by_cases hx0 : x ∈ Set.Ici (0 : ℝ)
    · by_cases hxT : x ≤ T₀
      · have hmem : x ∈ Set.Icc (0 : ℝ) T₀ := ⟨hx0, hxT⟩
        rw [Set.indicator_of_mem hx0, Set.indicator_of_mem hmem]
      · push Not at hxT
        rw [Set.indicator_of_mem hx0, Set.indicator_of_notMem (fun h => hxT.not_ge h.2), hz x hxT.le]
    · rw [Set.indicator_of_notMem hx0, Set.indicator_of_notMem (fun h => hx0 h.1)]
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Icc, heq]

private def a₀ : ℝ := ∫ s, g s ∂μ₀
private def m₀ : ℝ := ∫ s, (g s) ^ 2 ∂μ₀
private def m₁ : ℝ := ∫ s, s * (g s) ^ 2 ∂μ₀

private lemma integrable_g : Integrable g μ₀ :=
  integrable_of_continuous_zero_ge_T continuous_g (fun _ hx => g_eq_zero hx)

private lemma integrable_g_sq : Integrable (fun x => (g x) ^ 2) μ₀ :=
  integrable_of_continuous_zero_ge_T (continuous_g.pow 2) (fun _ hx => by simp [g_eq_zero hx])

private lemma integrable_mul_g_sq : Integrable (fun x => x * (g x) ^ 2) μ₀ :=
  integrable_of_continuous_zero_ge_T (continuous_id.mul (continuous_g.pow 2))
    (fun _ hx => by simp [g_eq_zero hx])

private lemma m₀_ge : 1 / (2 * A₀) ≤ m₀ := by
  have hA := A₀_pos
  dsimp only [m₀]
  rw [integral_μ₀_eq_intervalIntegral (fun _ hx => by simp [g_eq_zero hx])]
  have hc : Continuous (fun s => (g s) ^ 2) := continuous_g.pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1 / A₀)) (hc.intervalIntegrable (1 / A₀) T₀)]
  have h2 : 0 ≤ ∫ s in (1 / A₀)..T₀, (g s) ^ 2 :=
    intervalIntegral.integral_nonneg inv_A₀_le_T₀ (fun _ _ => sq_nonneg _)
  have h1 : (∫ s in (0 : ℝ)..(1 / A₀), (1 / 2 : ℝ)) ≤ ∫ s in (0 : ℝ)..(1 / A₀), (g s) ^ 2 := by
    apply intervalIntegral.integral_mono_on (by positivity)
      (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    intro s hs
    have hs_half : s ≤ T₀ / 2 := hs.2.trans inv_A₀_le_half_T₀
    rw [g_sq, ψ_eq_one hs_half, one_pow]
    have hAs : A₀ * s ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hs.2 hA.le
      rwa [mul_one_div_cancel hA.ne'] at this
    have hsq : (A₀ * s) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hA.le hs.1]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  have hcalc : 1 / A₀ * (1 / 2 : ℝ) = 1 / (2 * A₀) := by ring
  linarith

private lemma m₀_pos : 0 < m₀ := by
  have hA := A₀_pos
  exact lt_of_lt_of_le (by positivity) m₀_ge

private lemma m₀_le : m₀ ≤ 2 / A₀ := by
  have hA := A₀_pos
  have hT := T₀_pos
  dsimp only [m₀]
  rw [integral_μ₀_eq_intervalIntegral (fun _ hx => by simp [g_eq_zero hx])]
  have hc : Continuous (fun s => (g s) ^ 2) := continuous_g.pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1 / A₀)) (hc.intervalIntegrable (1 / A₀) T₀)]
  have h1 : (∫ s in (0 : ℝ)..(1 / A₀), (g s) ^ 2) ≤ 1 / A₀ := by
    calc (∫ s in (0 : ℝ)..(1 / A₀), (g s) ^ 2)
        ≤ ∫ s in (0 : ℝ)..(1 / A₀), (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on (by positivity)
            (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
          intro s _
          rw [g_sq]
          have hψ1 : (ψ s) ^ 2 ≤ 1 := by nlinarith [ψ_nonneg s, ψ_le_one s]
          rw [div_le_one (by positivity)]
          nlinarith [sq_nonneg (A₀ * s)]
      _ = 1 / A₀ := by simp
  have h2 : (∫ s in (1 / A₀)..T₀, (g s) ^ 2) ≤ 1 / A₀ := by
    have hcont_dom : ContinuousOn (fun s : ℝ => (A₀ ^ 2)⁻¹ * (s ^ 2)⁻¹) (Set.Icc (1 / A₀) T₀) := by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ (continuousOn_pow 2) ?_)
      intro s hs
      have hpos : 0 < s := lt_of_lt_of_le (by positivity) hs.1
      positivity
    have hftc : (∫ s in (1 / A₀)..T₀, (A₀ ^ 2)⁻¹ * (s ^ 2)⁻¹) =
        -((A₀ ^ 2)⁻¹ * T₀⁻¹) - -((A₀ ^ 2)⁻¹ * (1 / A₀)⁻¹) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => -((A₀ ^ 2)⁻¹ * s⁻¹)) ?_
        (hcont_dom.intervalIntegrable_of_Icc inv_A₀_le_T₀)
      intro s hs
      rw [Set.uIcc_of_le inv_A₀_le_T₀] at hs
      have hs0 : s ≠ 0 := (lt_of_lt_of_le (by positivity) hs.1).ne'
      have hd := ((hasDerivAt_inv hs0).const_mul (A₀ ^ 2)⁻¹).neg
      have hneg : (-fun y : ℝ => (A₀ ^ 2)⁻¹ * y⁻¹) = fun y : ℝ => -((A₀ ^ 2)⁻¹ * y⁻¹) := rfl
      rw [hneg] at hd
      convert hd using 1
      ring
    have hmono : (∫ s in (1 / A₀)..T₀, (g s) ^ 2) ≤
        ∫ s in (1 / A₀)..T₀, (A₀ ^ 2)⁻¹ * (s ^ 2)⁻¹ := by
      apply intervalIntegral.integral_mono_on inv_A₀_le_T₀
        (hc.intervalIntegrable _ _) (hcont_dom.intervalIntegrable_of_Icc inv_A₀_le_T₀)
      intro s hs
      have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs.1
      rw [g_sq]
      have hψ1 : (ψ s) ^ 2 ≤ 1 := by nlinarith [ψ_nonneg s, ψ_le_one s]
      calc (ψ s) ^ 2 / (1 + (A₀ * s) ^ 2)
          ≤ 1 / (A₀ * s) ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg (A₀ * s)]
        _ = (A₀ ^ 2)⁻¹ * (s ^ 2)⁻¹ := by
            rw [mul_pow, one_div, mul_inv]
    rw [hftc] at hmono
    have hsimp : -((A₀ ^ 2)⁻¹ * T₀⁻¹) - -((A₀ ^ 2)⁻¹ * (1 / A₀)⁻¹) =
        1 / A₀ - (A₀ ^ 2)⁻¹ * T₀⁻¹ := by
      field_simp [hA.ne', hT.ne']
      ring
    have hnn : 0 ≤ (A₀ ^ 2)⁻¹ * T₀⁻¹ := by positivity
    linarith
  have h2eq : 2 / A₀ = 1 / A₀ + 1 / A₀ := by ring
  linarith

private lemma a₀_ge : 999999 / (2 * A₀) ≤ a₀ := by
  have hA := A₀_pos
  have hT := T₀_pos
  dsimp only [a₀]
  rw [integral_μ₀_eq_intervalIntegral (fun _ hx => g_eq_zero hx)]
  have hc : Continuous g := continuous_g
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (T₀ / 2)) (hc.intervalIntegrable (T₀ / 2) T₀)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1 / A₀)) (hc.intervalIntegrable (1 / A₀) (T₀ / 2))]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..(1 / A₀), g s :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ => g_nonneg _)
  have h3 : 0 ≤ ∫ s in (T₀ / 2)..T₀, g s :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => g_nonneg _)
  have hcont_dom : ContinuousOn (fun s : ℝ => (2 * A₀)⁻¹ * s⁻¹) (Set.Icc (1 / A₀) (T₀ / 2)) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ continuousOn_id ?_)
    intro s hs
    exact (lt_of_lt_of_le (by positivity) hs.1).ne'
  have hftc : (∫ s in (1 / A₀)..(T₀ / 2), (2 * A₀)⁻¹ * s⁻¹) =
      (2 * A₀)⁻¹ * Real.log (T₀ / 2) - (2 * A₀)⁻¹ * Real.log (1 / A₀) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => (2 * A₀)⁻¹ * Real.log s) ?_
      (hcont_dom.intervalIntegrable_of_Icc inv_A₀_le_half_T₀)
    intro s hs
    rw [Set.uIcc_of_le inv_A₀_le_half_T₀] at hs
    have hs0 : s ≠ 0 := (lt_of_lt_of_le (by positivity) hs.1).ne'
    exact (Real.hasDerivAt_log hs0).const_mul (2 * A₀)⁻¹
  have h2 : (∫ s in (1 / A₀)..(T₀ / 2), (2 * A₀)⁻¹ * s⁻¹) ≤
      ∫ s in (1 / A₀)..(T₀ / 2), g s := by
    apply intervalIntegral.integral_mono_on inv_A₀_le_half_T₀
      (hcont_dom.intervalIntegrable_of_Icc inv_A₀_le_half_T₀) (hc.intervalIntegrable _ _)
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs.1
    have hAs : 1 ≤ A₀ * s := by
      have := mul_le_mul_of_nonneg_left hs.1 hA.le
      rwa [mul_one_div_cancel hA.ne'] at this
    dsimp only [g]
    rw [ψ_eq_one hs.2]
    have hsq_le : Real.sqrt (1 + (A₀ * s) ^ 2) ≤ 2 * A₀ * s := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * A₀ * s)]
      apply Real.sqrt_le_sqrt
      nlinarith
    calc (2 * A₀)⁻¹ * s⁻¹ = 1 / (2 * A₀ * s) := by field_simp [hA.ne', hspos.ne']
      _ ≤ 1 / Real.sqrt (1 + (A₀ * s) ^ 2) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsq_le
  have hlog_eq : (2 * A₀)⁻¹ * Real.log (T₀ / 2) - (2 * A₀)⁻¹ * Real.log (1 / A₀) =
      Real.log (R₀ / 2) / (2 * A₀) := by
    rw [← mul_sub, ← Real.log_div (half_pos hT).ne' (by positivity)]
    have hratio : (T₀ / 2) / (1 / A₀) = R₀ / 2 := by
      dsimp only [T₀]
      field_simp [hA.ne']
    rw [hratio, ← div_eq_inv_mul]
  have hlog_ge : 999999 / (2 * A₀) ≤ Real.log (R₀ / 2) / (2 * A₀) :=
    div_le_div_of_nonneg_right log_R₀_div_two (by positivity)
  linarith

private lemma a₀_pos : 0 < a₀ := by
  have hA := A₀_pos
  exact lt_of_lt_of_le (by positivity) a₀_ge

private lemma m₁_le : m₁ ≤ 1000001 / A₀ ^ 2 := by
  have hA := A₀_pos
  have hT := T₀_pos
  dsimp only [m₁]
  rw [integral_μ₀_eq_intervalIntegral (fun _ hx => by simp [g_eq_zero hx])]
  have hc : Continuous (fun s => s * (g s) ^ 2) := continuous_id.mul (continuous_g.pow 2)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1 / A₀)) (hc.intervalIntegrable (1 / A₀) T₀)]
  have h1 : (∫ s in (0 : ℝ)..(1 / A₀), s * (g s) ^ 2) ≤ 1 / A₀ ^ 2 := by
    calc (∫ s in (0 : ℝ)..(1 / A₀), s * (g s) ^ 2)
        ≤ ∫ s in (0 : ℝ)..(1 / A₀), (1 / A₀ : ℝ) := by
          apply intervalIntegral.integral_mono_on (by positivity)
            (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
          intro s hs
          have hg1 : (g s) ^ 2 ≤ 1 := by
            rw [g_sq, div_le_one (by positivity)]
            nlinarith [ψ_nonneg s, ψ_le_one s, sq_nonneg (A₀ * s)]
          nlinarith [hs.1, hs.2, sq_nonneg (g s)]
      _ = 1 / A₀ ^ 2 := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          ring
  have h2 : (∫ s in (1 / A₀)..T₀, s * (g s) ^ 2) ≤ 1000000 / A₀ ^ 2 := by
    have hcont_dom : ContinuousOn (fun s : ℝ => (A₀ ^ 2)⁻¹ * s⁻¹) (Set.Icc (1 / A₀) T₀) := by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ continuousOn_id ?_)
      intro s hs
      exact (lt_of_lt_of_le (by positivity) hs.1).ne'
    have hftc : (∫ s in (1 / A₀)..T₀, (A₀ ^ 2)⁻¹ * s⁻¹) =
        (A₀ ^ 2)⁻¹ * Real.log T₀ - (A₀ ^ 2)⁻¹ * Real.log (1 / A₀) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => (A₀ ^ 2)⁻¹ * Real.log s) ?_
        (hcont_dom.intervalIntegrable_of_Icc inv_A₀_le_T₀)
      intro s hs
      rw [Set.uIcc_of_le inv_A₀_le_T₀] at hs
      have hs0 : s ≠ 0 := (lt_of_lt_of_le (by positivity) hs.1).ne'
      exact (Real.hasDerivAt_log hs0).const_mul (A₀ ^ 2)⁻¹
    have hmono : (∫ s in (1 / A₀)..T₀, s * (g s) ^ 2) ≤
        ∫ s in (1 / A₀)..T₀, (A₀ ^ 2)⁻¹ * s⁻¹ := by
      apply intervalIntegral.integral_mono_on inv_A₀_le_T₀
        (hc.intervalIntegrable _ _) (hcont_dom.intervalIntegrable_of_Icc inv_A₀_le_T₀)
      intro s hs
      have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs.1
      rw [g_sq]
      have hψ1 : (ψ s) ^ 2 ≤ 1 := by nlinarith [ψ_nonneg s, ψ_le_one s]
      calc s * ((ψ s) ^ 2 / (1 + (A₀ * s) ^ 2))
          ≤ s * (1 / (A₀ * s) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ hspos.le
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg (A₀ * s)]
        _ = (A₀ ^ 2)⁻¹ * s⁻¹ := by field_simp [hA.ne', hspos.ne']
    rw [hftc] at hmono
    have hlog_eq : (A₀ ^ 2)⁻¹ * Real.log T₀ - (A₀ ^ 2)⁻¹ * Real.log (1 / A₀) =
        1000000 / A₀ ^ 2 := by
      rw [← mul_sub, ← Real.log_div hT.ne' (by positivity)]
      have hratio : T₀ / (1 / A₀) = R₀ := by
        dsimp only [T₀]
        field_simp [hA.ne']
      rw [hratio, log_R₀, ← div_eq_inv_mul]
    linarith
  have hsum_eq : 1000001 / A₀ ^ 2 = 1 / A₀ ^ 2 + 1000000 / A₀ ^ 2 := by ring
  linarith

private lemma ae_nonneg_pi (m : ℕ) : ∀ᵐ t ∂(μpi m), ∀ i : Fin m, 0 ≤ t i := by
  rw [ae_all_iff]
  intro i
  have h1 : ∀ᵐ x ∂μ₀, (0 : ℝ) ≤ x := ae_restrict_mem measurableSet_Ici
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => μ₀) i).ae h1

private lemma prod_fin_cons {n : ℕ} (h : ℝ → ℝ) (s : ℝ) (t : Fin n → ℝ) :
    (∏ i : Fin (n + 1), h ((Fin.cons s t : Fin (n + 1) → ℝ) i)) = h s * ∏ j : Fin n, h (t j) := by
  rw [Fin.prod_univ_succ]
  simp

private lemma sum_fin_cons {n : ℕ} (s : ℝ) (t : Fin n → ℝ) :
    (∑ i : Fin (n + 1), (Fin.cons s t : Fin (n + 1) → ℝ) i) = s + ∑ j : Fin n, t j := by
  rw [Fin.sum_univ_succ]
  simp

private lemma integrable_fintype_prod {m : ℕ} (f : Fin m → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i) μ₀) :
    Integrable (fun t : Fin m → ℝ => ∏ i : Fin m, f i (t i)) (μpi m) := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have : IsFiniteMeasure (μpi 0) := ⟨by rw [Measure.pi_univ]; simp⟩
    exact integrable_const 1
  | succ m ih =>
    have heq := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ₀) 0)
    have h1 : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)) (μ₀.prod (μpi m)) :=
      (hf 0).mul_prod (ih (fun j => f j.succ) (fun j => hf j.succ))
    have hcomp := (heq.integrable_comp_emb
      (g := fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j))
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).measurableEmbedding).mpr h1
    convert hcomp using 1
    ext t
    simp [Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]

private lemma integral_prod_g_sq (m : ℕ) :
    (∫ t : Fin m → ℝ, (∏ i : Fin m, (g (t i)) ^ 2) ∂(μpi m)) = m₀ ^ m := by
  have h := MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin m => μ₀)
    (f := fun _ (x : ℝ) => (g x) ^ 2)
  rw [h]
  simp [m₀, Finset.prod_const]

private lemma integrable_prod_g_sq (m : ℕ) :
    Integrable (fun t : Fin m → ℝ => ∏ i : Fin m, (g (t i)) ^ 2) (μpi m) :=
  integrable_fintype_prod (fun _ x => (g x) ^ 2) (fun _ => integrable_g_sq)

private lemma coord_mul_prod_eq (m : ℕ) (i : Fin m) (t : Fin m → ℝ) :
    t i * ∏ j : Fin m, (g (t j)) ^ 2 =
      ∏ j : Fin m, (fun j (x : ℝ) => if j = i then x * (g x) ^ 2 else (g x) ^ 2) j (t j) := by
  have hL : (∏ j : Fin m, (g (t j)) ^ 2) =
      (g (t i)) ^ 2 * ∏ j ∈ Finset.univ.erase i, (g (t j)) ^ 2 :=
    (Finset.mul_prod_erase Finset.univ (fun j : Fin m => (g (t j)) ^ 2) (Finset.mem_univ i)).symm
  have hR : (∏ j : Fin m, (if j = i then t j * (g (t j)) ^ 2 else (g (t j)) ^ 2 : ℝ)) =
      (t i * (g (t i)) ^ 2) *
        ∏ j ∈ Finset.univ.erase i, (if j = i then t j * (g (t j)) ^ 2 else (g (t j)) ^ 2 : ℝ) := by
    have h := (Finset.mul_prod_erase Finset.univ
      (fun j : Fin m => (if j = i then t j * (g (t j)) ^ 2 else (g (t j)) ^ 2 : ℝ))
      (Finset.mem_univ i)).symm
    simpa only [ite_true] using h
  dsimp only
  rw [hL, hR, ← mul_assoc]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j ≠ i := Finset.ne_of_mem_erase hj
  simp [hne]

private lemma integrable_coord_mul_prod_g_sq (m : ℕ) (i : Fin m) :
    Integrable (fun t : Fin m → ℝ => t i * ∏ j : Fin m, (g (t j)) ^ 2) (μpi m) := by
  have heq : (fun t : Fin m → ℝ => t i * ∏ j : Fin m, (g (t j)) ^ 2) =
      fun t : Fin m → ℝ =>
        ∏ j : Fin m, (fun j (x : ℝ) => if j = i then x * (g x) ^ 2 else (g x) ^ 2) j (t j) :=
    funext (coord_mul_prod_eq m i)
  rw [heq]
  refine integrable_fintype_prod
    (fun j (x : ℝ) => if j = i then x * (g x) ^ 2 else (g x) ^ 2) ?_
  intro j
  by_cases hji : j = i
  · simpa [hji] using integrable_mul_g_sq
  · simpa [hji] using integrable_g_sq

private lemma integral_coord_mul_prod_g_sq (m : ℕ) (i : Fin m) :
    (∫ t : Fin m → ℝ, t i * (∏ j : Fin m, (g (t j)) ^ 2) ∂(μpi m)) = m₁ * m₀ ^ (m - 1) := by
  have heq : (fun t : Fin m → ℝ => t i * ∏ j : Fin m, (g (t j)) ^ 2) =
      fun t : Fin m → ℝ =>
        ∏ j : Fin m, (fun j (x : ℝ) => if j = i then x * (g x) ^ 2 else (g x) ^ 2) j (t j) :=
    funext (coord_mul_prod_eq m i)
  rw [heq]
  have h := MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin m => μ₀)
    (f := fun j (x : ℝ) => if j = i then x * (g x) ^ 2 else (g x) ^ 2)
  rw [h, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [ite_true]
  have hrest : (∏ j ∈ Finset.univ.erase i,
      ∫ x, (if j = i then x * (g x) ^ 2 else (g x) ^ 2) ∂μ₀) = m₀ ^ (m - 1) := by
    have hcongr : (∏ j ∈ Finset.univ.erase i,
        ∫ x, (if j = i then x * (g x) ^ 2 else (g x) ^ 2) ∂μ₀) =
        ∏ _j ∈ Finset.univ.erase i, m₀ := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hne, m₀]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  rw [hrest]
  rfl

private lemma markov_indicator_ge (m : ℕ) (c : ℝ) (hc : 0 < c) :
    m₀ ^ m - (m : ℝ) * m₁ / c * m₀ ^ (m - 1) ≤
      ∫ t : Fin m → ℝ,
        ({t : Fin m → ℝ | ∑ i : Fin m, t i ≤ c}).indicator
          (fun t => ∏ i : Fin m, (g (t i)) ^ 2) t ∂(μpi m) := by
  let S : Set (Fin m → ℝ) := {t | ∑ i : Fin m, t i ≤ c}
  let P : (Fin m → ℝ) → ℝ := fun t => ∏ i : Fin m, (g (t i)) ^ 2
  have hS_meas : MeasurableSet S :=
    isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      |>.measurableSet
  have hP_int : Integrable P (μpi m) := integrable_prod_g_sq m
  have hsum_int : Integrable (fun t => ∑ i : Fin m, t i * P t) (μpi m) :=
    integrable_finsetSum Finset.univ fun i _ => integrable_coord_mul_prod_g_sq m i
  have hlhs_int : Integrable (fun t => P t - c⁻¹ * ∑ i : Fin m, t i * P t) (μpi m) :=
    hP_int.sub (hsum_int.const_mul c⁻¹)
  have hrhs_int : Integrable (S.indicator P) (μpi m) := hP_int.indicator hS_meas
  have hle_ae : ∀ᵐ t ∂(μpi m), P t - c⁻¹ * ∑ i : Fin m, t i * P t ≤ S.indicator P t := by
    filter_upwards [ae_nonneg_pi m] with t ht
    have hPnn : 0 ≤ P t := Finset.prod_nonneg fun i _ => sq_nonneg _
    have hsum_eq : (∑ i : Fin m, t i * P t) = (∑ i : Fin m, t i) * P t := by
      rw [Finset.sum_mul]
    rw [hsum_eq]
    by_cases hmem : t ∈ S
    · rw [Set.indicator_of_mem hmem]
      have hts : 0 ≤ ∑ i : Fin m, t i := Finset.sum_nonneg fun i _ => ht i
      have : 0 ≤ c⁻¹ * ((∑ i : Fin m, t i) * P t) := by positivity
      linarith
    · rw [Set.indicator_of_notMem hmem]
      have hgt : c < ∑ i : Fin m, t i := not_le.mp hmem
      have h1 : 1 ≤ c⁻¹ * ∑ i : Fin m, t i := by
        rw [inv_mul_eq_div, one_le_div hc]
        exact hgt.le
      nlinarith
  have hint := integral_mono_ae hlhs_int hrhs_int hle_ae
  rw [integral_sub hP_int (hsum_int.const_mul c⁻¹), integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => integrable_coord_mul_prod_g_sq m i)] at hint
  have hsum_val : (∑ i : Fin m, ∫ t : Fin m → ℝ, t i * P t ∂(μpi m)) =
      (m : ℝ) * (m₁ * m₀ ^ (m - 1)) := by
    dsimp only [P]
    simp_rw [integral_coord_mul_prod_g_sq m]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_val, integral_prod_g_sq m] at hint
  have hcalc : c⁻¹ * ((m : ℝ) * (m₁ * m₀ ^ (m - 1))) = (m : ℝ) * m₁ / c * m₀ ^ (m - 1) := by
    ring
  linarith

private lemma k₀_m₁_div_m₀ : (k₀ : ℝ) * m₁ / m₀ ≤ 1 / 200 := by
  have hm0 := m₀_ge
  have hm1 := m₁_le
  have hA := A₀_pos
  have hk := k₀_pos
  rw [div_le_iff₀ m₀_pos]
  calc (k₀ : ℝ) * m₁ ≤ (k₀ : ℝ) * (1000001 / A₀ ^ 2) :=
        mul_le_mul_of_nonneg_left hm1 hk.le
    _ = 1 / 200 * (1 / (2 * A₀)) := by
        dsimp only [A₀]
        field_simp [hA.ne', hk.ne']
        ring
    _ ≤ 1 / 200 * m₀ := mul_le_mul_of_nonneg_left hm0 (by norm_num)

private lemma I_le :
    (∫ t : Fin k₀ → ℝ, (F t) ^ 2 ∂(μpi k₀)) ≤ m₀ ^ k₀ := by
  rw [← integral_prod_g_sq k₀]
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun t => sq_nonneg _
  · exact integrable_prod_g_sq k₀
  · exact Filter.Eventually.of_forall fun t => by
      dsimp only
      have h := F_le_prod t
      have h0 := F_nonneg t
      rw [Finset.prod_pow]
      nlinarith

private lemma I_ge :
    (99 / 100 : ℝ) * m₀ ^ k₀ ≤ ∫ t : Fin k₀ → ℝ, (F t) ^ 2 ∂(μpi k₀) := by
  let S : Set (Fin k₀ → ℝ) := {t | ∑ i : Fin k₀, t i ≤ 4 / 5}
  let P : (Fin k₀ → ℝ) → ℝ := fun t => ∏ i : Fin k₀, (g (t i)) ^ 2
  have hS_meas : MeasurableSet S :=
    isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      |>.measurableSet
  have hF2_int : Integrable (fun t => (F t) ^ 2) (μpi k₀) := by
    refine (integrable_prod_g_sq k₀).mono' (continuous_F.pow 2).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Finset.prod_pow]
      have h := F_le_prod t
      have h0 := F_nonneg t
      nlinarith
  have hle : ∀ t, S.indicator P t ≤ (F t) ^ 2 := by
    intro t
    by_cases hmem : t ∈ S
    · rw [Set.indicator_of_mem hmem]
      dsimp only [F, P]
      rw [χ_eq_one hmem, one_mul, Finset.prod_pow]
    · rw [Set.indicator_of_notMem hmem]
      exact sq_nonneg _
  have h1 : (∫ t, S.indicator P t ∂(μpi k₀)) ≤ ∫ t, (F t) ^ 2 ∂(μpi k₀) :=
    integral_mono ((integrable_prod_g_sq k₀).indicator hS_meas) hF2_int hle
  have h2 := markov_indicator_ge k₀ (4 / 5) (by norm_num)
  have hpow : m₀ ^ k₀ = m₀ * m₀ ^ (k₀ - 1) := by
    have hk1 : 1 ≤ k₀ := by dsimp only [k₀]; omega
    conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
  have hratio : (k₀ : ℝ) * m₁ / (4 / 5) * m₀ ^ (k₀ - 1) ≤ (1 / 100 : ℝ) * m₀ ^ k₀ := by
    rw [hpow]
    have hm := k₀_m₁_div_m₀
    have hm0p := m₀_pos
    have hpow_nn : 0 ≤ m₀ ^ (k₀ - 1) := pow_nonneg hm0p.le _
    have hkm1 : (k₀ : ℝ) * m₁ ≤ (1 / 200 : ℝ) * m₀ := (div_le_iff₀ hm0p).mp hm
    have hstep : (k₀ : ℝ) * m₁ / (4 / 5) ≤ (1 / 100 : ℝ) * m₀ := by linarith
    nlinarith
  linarith

private lemma J_ge :
    (99 / 100 : ℝ) * a₀ ^ 2 * m₀ ^ (9 * K'₀ + 8) ≤
      ∫ t : Fin (9 * K'₀ + 8) → ℝ, (∫ s, F (Fin.cons s t) ∂μ₀) ^ 2 ∂(μpi (9 * K'₀ + 8)) := by
  let m := 9 * K'₀ + 8
  let S : Set (Fin m → ℝ) := {t | ∑ i : Fin m, t i ≤ 3 / 4}
  let P : (Fin m → ℝ) → ℝ := fun t => ∏ i : Fin m, (g (t i)) ^ 2
  have hS_meas : MeasurableSet S :=
    isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      |>.measurableSet
  have hinner_meas : StronglyMeasurable (fun t : Fin m → ℝ => ∫ s, F (Fin.cons s t) ∂μ₀) := by
    have hcont : Continuous (fun p : (Fin m → ℝ) × ℝ => F (Fin.cons p.2 p.1)) := by
      refine continuous_F.comp ?_
      refine continuous_pi fun i => ?_
      refine Fin.cases ?_ ?_ i
      · simpa using continuous_snd
      · intro j
        exact (continuous_apply j).comp continuous_fst
    exact hcont.stronglyMeasurable.integral_prod_right
  have hinner_le : ∀ t : Fin m → ℝ,
      0 ≤ (∫ s, F (Fin.cons s t) ∂μ₀) ∧
      (∫ s, F (Fin.cons s t) ∂μ₀) ≤ a₀ * ∏ j : Fin m, g (t j) := by
    intro t
    refine ⟨integral_nonneg fun s => F_nonneg _, ?_⟩
    have hdom : Integrable (fun s => g s * ∏ j : Fin m, g (t j)) μ₀ :=
      integrable_g.mul_const _
    have hle := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun s => F_nonneg (Fin.cons s t))
      hdom
      (Filter.Eventually.of_forall fun s => by
        have h := F_le_prod (Fin.cons s t)
        have hprod := prod_fin_cons (n := m) g s t
        exact h.trans_eq hprod)
    rwa [integral_mul_const] at hle
  have hJ_int : Integrable (fun t : Fin m → ℝ => (∫ s, F (Fin.cons s t) ∂μ₀) ^ 2) (μpi m) := by
    refine ((integrable_prod_g_sq m).const_mul (a₀ ^ 2)).mono'
      (hinner_meas.pow 2).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Finset.prod_pow]
      obtain ⟨h0, h1⟩ := hinner_le t
      have hsq : (∫ s, F (Fin.cons s t) ∂μ₀) ^ 2 ≤ (a₀ * ∏ j : Fin m, g (t j)) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
      rwa [mul_pow] at hsq
  have hpt : ∀ t : Fin m → ℝ,
      a₀ ^ 2 * S.indicator P t ≤ (∫ s, F (Fin.cons s t) ∂μ₀) ^ 2 := by
    intro t
    by_cases hmem : t ∈ S
    · rw [Set.indicator_of_mem hmem]
      have hcongr : (fun s : ℝ => F (Fin.cons s t)) = fun s : ℝ => g s * ∏ j : Fin m, g (t j) := by
        ext s
        dsimp only [F]
        have hprod : (∏ i : Fin k₀, g ((Fin.cons s t : Fin (m + 1) → ℝ) i)) =
            g s * ∏ j : Fin m, g (t j) :=
          prod_fin_cons (n := m) g s t
        have hsum_eq : (∑ i : Fin k₀, (Fin.cons s t : Fin (m + 1) → ℝ) i) =
            s + ∑ j : Fin m, t j :=
          sum_fin_cons (n := m) s t
        rw [hprod, hsum_eq]
        by_cases hsT : s ≤ T₀
        · have hsum : s + ∑ j : Fin m, t j ≤ 4 / 5 := by
            have hT := T₀_le_one_div_twenty
            have ht : ∑ j : Fin m, t j ≤ 3 / 4 := hmem
            linarith
          rw [χ_eq_one hsum, one_mul]
        · push Not at hsT
          rw [g_eq_zero hsT.le, zero_mul, mul_zero]
      rw [hcongr, integral_mul_const, mul_pow, ← Finset.prod_pow]
      rfl
    · rw [Set.indicator_of_notMem hmem, mul_zero]
      exact sq_nonneg _
  have h1 : (∫ t : Fin m → ℝ, a₀ ^ 2 * S.indicator P t ∂(μpi m)) ≤
      ∫ t : Fin m → ℝ, (∫ s, F (Fin.cons s t) ∂μ₀) ^ 2 ∂(μpi m) :=
    integral_mono (((integrable_prod_g_sq m).indicator hS_meas).const_mul (a₀ ^ 2)) hJ_int hpt
  rw [integral_const_mul] at h1
  have h2 := markov_indicator_ge m (3 / 4) (by norm_num)
  have hm_ge1 : 1 ≤ m := by dsimp only [m]; omega
  have hm_le_k : (m : ℝ) ≤ (k₀ : ℝ) := by
    dsimp only [m, k₀]
    exact_mod_cast (by omega : 9 * K'₀ + 8 ≤ 9 * (K'₀ + 1))
  have hpow : m₀ ^ m = m₀ * m₀ ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm_ge1, pow_succ']
  have hratio : (m : ℝ) * m₁ / (3 / 4) * m₀ ^ (m - 1) ≤ (1 / 100 : ℝ) * m₀ ^ m := by
    rw [hpow]
    have hm := k₀_m₁_div_m₀
    have hm0p := m₀_pos
    have hm1nn : 0 ≤ m₁ := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      exact mul_nonneg hs (sq_nonneg _)
    have hpow_nn : 0 ≤ m₀ ^ (m - 1) := pow_nonneg hm0p.le _
    have hkm1 : (k₀ : ℝ) * m₁ ≤ (1 / 200 : ℝ) * m₀ := (div_le_iff₀ hm0p).mp hm
    have hmm1 : (m : ℝ) * m₁ ≤ (k₀ : ℝ) * m₁ := mul_le_mul_of_nonneg_right hm_le_k hm1nn
    have hstep : (m : ℝ) * m₁ / (3 / 4) ≤ (1 / 100 : ℝ) * m₀ := by linarith
    nlinarith
  have ha2 : 0 ≤ a₀ ^ 2 := sq_nonneg _
  have h3 : (99 / 100 : ℝ) * m₀ ^ m ≤ ∫ t, S.indicator P t ∂(μpi m) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 ha2
  linarith

private lemma K_le :
    (∫ t : Fin (9 * K'₀ + 7) → ℝ,
      (∫ s₁, (∫ s₂, F (Fin.cons s₁ (Fin.cons s₂ t)) ∂μ₀) ∂μ₀) ^ 2 ∂(μpi (9 * K'₀ + 7))) ≤
    a₀ ^ 4 * m₀ ^ (9 * K'₀ + 7) := by
  let m := 9 * K'₀ + 7
  have hinner2 : ∀ (t : Fin m → ℝ) (s₁ : ℝ),
      0 ≤ (∫ s₂, F (Fin.cons s₁ (Fin.cons s₂ t)) ∂μ₀) ∧
      (∫ s₂, F (Fin.cons s₁ (Fin.cons s₂ t)) ∂μ₀) ≤ a₀ * g s₁ * ∏ j : Fin m, g (t j) := by
    intro t s₁
    refine ⟨integral_nonneg fun s₂ => F_nonneg _, ?_⟩
    have hdom : Integrable (fun s₂ => g s₂ * (g s₁ * ∏ j : Fin m, g (t j))) μ₀ :=
      integrable_g.mul_const _
    have hle := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun s₂ => F_nonneg _)
      hdom
      (Filter.Eventually.of_forall fun s₂ => by
        have h := F_le_prod (Fin.cons s₁ (Fin.cons s₂ t))
        have h1 : (∏ i : Fin k₀, g ((Fin.cons s₁ (Fin.cons s₂ t) : Fin (m + 1 + 1) → ℝ) i)) =
            g s₁ * ∏ j : Fin (m + 1), g ((Fin.cons s₂ t : Fin (m + 1) → ℝ) j) :=
          prod_fin_cons (n := m + 1) g s₁ (Fin.cons s₂ t)
        have h2 : (∏ j : Fin (m + 1), g ((Fin.cons s₂ t : Fin (m + 1) → ℝ) j)) =
            g s₂ * ∏ j : Fin m, g (t j) :=
          prod_fin_cons (n := m) g s₂ t
        rw [h1, h2] at h
        linarith)
    rw [integral_mul_const] at hle
    dsimp only [a₀]
    linarith
  have hinner1 : ∀ t : Fin m → ℝ,
      0 ≤ (∫ s₁, (∫ s₂, F (Fin.cons s₁ (Fin.cons s₂ t)) ∂μ₀) ∂μ₀) ∧
      (∫ s₁, (∫ s₂, F (Fin.cons s₁ (Fin.cons s₂ t)) ∂μ₀) ∂μ₀) ≤
        a₀ ^ 2 * ∏ j : Fin m, g (t j) := by
    intro t
    refine ⟨integral_nonneg fun s₁ => (hinner2 t s₁).1, ?_⟩
    have hdom : Integrable (fun s₁ => g s₁ * (a₀ * ∏ j : Fin m, g (t j))) μ₀ :=
      integrable_g.mul_const _
    have hle := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun s₁ => (hinner2 t s₁).1)
      hdom
      (Filter.Eventually.of_forall fun s₁ => by
        have h := (hinner2 t s₁).2
        linarith)
    rw [integral_mul_const] at hle
    dsimp only [a₀] at hle ⊢
    linarith
  have hdom_t : Integrable (fun t : Fin m → ℝ => a₀ ^ 4 * ∏ j : Fin m, (g (t j)) ^ 2) (μpi m) :=
    (integrable_prod_g_sq m).const_mul (a₀ ^ 4)
  have hle := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun t => sq_nonneg _)
    hdom_t
    (Filter.Eventually.of_forall fun t => by
      obtain ⟨h0, h1⟩ := hinner1 t
      have hsq : (∫ s₁, (∫ s₂, F (Fin.cons s₁ (Fin.cons s₂ t)) ∂μ₀) ∂μ₀) ^ 2 ≤
          (a₀ ^ 2 * ∏ j : Fin m, g (t j)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      rw [mul_pow, ← Finset.prod_pow] at hsq
      have ha4 : (a₀ ^ 2) ^ 2 = a₀ ^ 4 := by ring
      rwa [ha4] at hsq)
  rw [integral_const_mul, integral_prod_g_sq m] at hle
  exact hle

end

end OMA.P_Merikoski_H1

theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2_H1_R1.H1 := by
  open OMA.P_Merikoski_H1 in
  let lam : ℝ := (k₀ : ℝ) * a₀ ^ 2 / m₀
  have hlam_ge : (300 : ℝ) ≤ lam := by
    dsimp only [lam]
    have ha := a₀_ge
    have hm := m₀_le
    have hA := A₀_pos
    have hk := k₀_pos
    have hm0p := m₀_pos
    rw [le_div_iff₀ hm0p]
    have ha2 : (999999 / (2 * A₀)) ^ 2 ≤ a₀ ^ 2 :=
      pow_le_pow_left₀ (by positivity) ha 2
    have hstep1 : 300 * m₀ ≤ 300 * (2 / A₀) := by linarith
    have hstep2 : 300 * (2 / A₀) ≤ (k₀ : ℝ) * (999999 / (2 * A₀)) ^ 2 := by
      dsimp only [A₀]
      field_simp [hA.ne', hk.ne']
      norm_num
    have hstep3 : (k₀ : ℝ) * (999999 / (2 * A₀)) ^ 2 ≤ (k₀ : ℝ) * a₀ ^ 2 :=
      mul_le_mul_of_nonneg_left ha2 hk.le
    linarith
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) hlam_ge
  let θ : ℝ := 9 / (4 * lam)
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ 3 / 400 := by
    dsimp only [θ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hθ_lt : θ < 1 / 4 := by linarith
  refine ⟨K'₀, θ, F, hθ_pos, hθ_lt, contDiff_F, F_nonneg, F_perm,
    fun t _ hs => F_eq_zero_of_sum_ge_one t hs, ?_, ?_⟩
  · have hI := I_ge
    have hm0p := m₀_pos
    have hpow : 0 < m₀ ^ k₀ := pow_pos hm0p _
    linarith
  · let I := ∫ t : Fin k₀ → ℝ, (F t) ^ 2 ∂(μpi k₀)
    let J := ∫ t : Fin (9 * K'₀ + 8) → ℝ, (∫ s, F (Fin.cons s t) ∂μ₀) ^ 2 ∂(μpi (9 * K'₀ + 8))
    let K := ∫ t : Fin (9 * K'₀ + 7) → ℝ,
      (∫ s₁, (∫ s₂, F (Fin.cons s₁ (Fin.cons s₂ t)) ∂μ₀) ∂μ₀) ^ 2 ∂(μpi (9 * K'₀ + 7))
    have hk_cast : (9 : ℝ) * ((K'₀ : ℝ) + 1) = (k₀ : ℝ) := by
      dsimp only [k₀]
      push_cast
      ring
    rw [hk_cast]
    change 1 < θ * ((k₀ : ℝ) * J / I) -
      ((9 * ((K'₀ + 1) * K'₀ / 2) : ℕ) : ℝ) * (θ ^ 2 / (1 / 4 - θ)) * (K / I)
    have hI_le : I ≤ m₀ ^ k₀ := I_le
    have hI_ge : (99 / 100 : ℝ) * m₀ ^ k₀ ≤ I := I_ge
    have hJ_ge : (99 / 100 : ℝ) * a₀ ^ 2 * m₀ ^ (9 * K'₀ + 8) ≤ J := J_ge
    have hK_le : K ≤ a₀ ^ 4 * m₀ ^ (9 * K'₀ + 7) := K_le
    have hm0p := m₀_pos
    have ha0p := a₀_pos
    have hk0p := k₀_pos
    have hI_pos : 0 < I := lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hm0p _)) hI_ge
    have hpow1 : m₀ ^ k₀ = m₀ ^ (9 * K'₀ + 8) * m₀ := by
      have heq : k₀ = (9 * K'₀ + 8) + 1 := by dsimp only [k₀]; omega
      rw [heq, pow_succ]
    have hpow2 : m₀ ^ k₀ = m₀ ^ (9 * K'₀ + 7) * m₀ ^ 2 := by
      have heq : k₀ = (9 * K'₀ + 7) + 2 := by dsimp only [k₀]; omega
      rw [heq, pow_add]
    have hterm1 : (99 / 100 : ℝ) * (9 / 4 : ℝ) ≤ θ * ((k₀ : ℝ) * J / I) := by
      have hJI : (99 / 100 : ℝ) * (a₀ ^ 2 / m₀) ≤ J / I := by
        rw [le_div_iff₀ hI_pos]
        calc (99 / 100 : ℝ) * (a₀ ^ 2 / m₀) * I
            ≤ (99 / 100 : ℝ) * (a₀ ^ 2 / m₀) * m₀ ^ k₀ :=
              mul_le_mul_of_nonneg_left hI_le (by positivity)
          _ = (99 / 100 : ℝ) * a₀ ^ 2 * m₀ ^ (9 * K'₀ + 8) := by
              rw [hpow1]
              field_simp [hm0p.ne']
          _ ≤ J := hJ_ge
      have hθlam : θ * lam = 9 / 4 := by
        dsimp only [θ]
        field_simp [hlam_pos.ne']
      calc (99 / 100 : ℝ) * (9 / 4 : ℝ) = θ * ((k₀ : ℝ) * ((99 / 100 : ℝ) * (a₀ ^ 2 / m₀))) := by
            rw [← hθlam]
            dsimp only [lam]
            ring
        _ ≤ θ * ((k₀ : ℝ) * (J / I)) := by
            apply mul_le_mul_of_nonneg_left _ hθ_pos.le
            exact mul_le_mul_of_nonneg_left hJI hk0p.le
        _ = θ * ((k₀ : ℝ) * J / I) := by ring
    have hcoeff : ((9 * ((K'₀ + 1) * K'₀ / 2) : ℕ) : ℝ) ≤ (k₀ : ℝ) ^ 2 / 18 := by
      have hnat : 2 * (9 * ((K'₀ + 1) * K'₀ / 2)) ≤ 9 * ((K'₀ + 1) * K'₀) := by
        have := Nat.mul_div_le ((K'₀ + 1) * K'₀) 2
        omega
      have hnat2 : 18 * (9 * ((K'₀ + 1) * K'₀ / 2)) ≤ k₀ ^ 2 := by
        dsimp only [k₀]
        nlinarith [Nat.mul_div_le ((K'₀ + 1) * K'₀) 2]
      have hreal : (18 : ℝ) * ((9 * ((K'₀ + 1) * K'₀ / 2) : ℕ) : ℝ) ≤ (k₀ : ℝ) ^ 2 := by
        exact_mod_cast hnat2
      linarith
    have hKI : K / I ≤ (100 / 99 : ℝ) * (a₀ ^ 2 / m₀) ^ 2 := by
      rw [div_le_iff₀ hI_pos]
      calc K ≤ a₀ ^ 4 * m₀ ^ (9 * K'₀ + 7) := hK_le
        _ = (100 / 99 : ℝ) * (a₀ ^ 2 / m₀) ^ 2 * ((99 / 100 : ℝ) * m₀ ^ k₀) := by
            rw [hpow2]
            field_simp [hm0p.ne']
        _ ≤ (100 / 99 : ℝ) * (a₀ ^ 2 / m₀) ^ 2 * I :=
            mul_le_mul_of_nonneg_left hI_ge (by positivity)
    have hdenom : (97 / 400 : ℝ) ≤ 1 / 4 - θ := by linarith
    have hterm2 : ((9 * ((K'₀ + 1) * K'₀ / 2) : ℕ) : ℝ) * (θ ^ 2 / (1 / 4 - θ)) * (K / I) ≤
        (100 / 99 : ℝ) / (18 * (97 / 400 : ℝ)) * (9 / 4 : ℝ) ^ 2 := by
      have hθlam : θ * lam = 9 / 4 := by
        dsimp only [θ]
        field_simp [hlam_pos.ne']
      have h1 : θ ^ 2 / (1 / 4 - θ) ≤ θ ^ 2 / (97 / 400 : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hdenom
      have hKnn : 0 ≤ K / I := div_nonneg (integral_nonneg fun _ => sq_nonneg _) hI_pos.le
      calc ((9 * ((K'₀ + 1) * K'₀ / 2) : ℕ) : ℝ) * (θ ^ 2 / (1 / 4 - θ)) * (K / I)
          ≤ ((k₀ : ℝ) ^ 2 / 18) * (θ ^ 2 / (97 / 400 : ℝ)) *
              ((100 / 99 : ℝ) * (a₀ ^ 2 / m₀) ^ 2) := by
            have ha1 : ((9 * ((K'₀ + 1) * K'₀ / 2) : ℕ) : ℝ) * (θ ^ 2 / (1 / 4 - θ)) ≤
                ((k₀ : ℝ) ^ 2 / 18) * (θ ^ 2 / (97 / 400 : ℝ)) :=
              mul_le_mul hcoeff h1 (by positivity) (by positivity)
            exact mul_le_mul ha1 hKI hKnn (by positivity)
        _ = (100 / 99 : ℝ) / (18 * (97 / 400 : ℝ)) * (θ * lam) ^ 2 := by
            dsimp only [lam]
            ring
        _ = (100 / 99 : ℝ) / (18 * (97 / 400 : ℝ)) * (9 / 4 : ℝ) ^ 2 := by rw [hθlam]
    linarith
