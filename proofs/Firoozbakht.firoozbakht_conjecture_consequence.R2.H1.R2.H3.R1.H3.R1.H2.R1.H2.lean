import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Complex Real Set Filter Topology MeasureTheory

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2

private noncomputable def emTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((k + 1 : ℕ) : ℂ) ^ (-s) - (((k : ℂ) ^ (1 - s) - ((k + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1))

private lemma cpow_ofReal_deriv {x : ℝ} (hx : 0 < x) (a : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ a) (a * (x : ℂ) ^ (a - 1)) x := by
  have hmem : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
  have h1 : HasDerivAt (fun z : ℂ => z ^ a) (a * (x : ℂ) ^ (a - 1)) (x : ℂ) := by
    simpa [mul_comm] using (hasDerivAt_id (x : ℂ)).cpow_const hmem
  simpa using h1.comp_ofReal

private lemma emTerm_eq_integral {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs1 : s ≠ 1) :
    emTerm k s = -s * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      (((x - (k : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hs1' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  let G : ℝ → ℂ := fun x =>
    (((x - (k : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-s)) - (x : ℂ) ^ (1 - s) / (1 - s)
  have hderiv : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt G (-s * ((((x - (k : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))))) x := by
    intro x hx
    rw [Set.uIcc_of_le hk_le] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le hk_pos hx.1
    have hd1 : HasDerivAt (fun t : ℝ => ((t - (k : ℝ) : ℝ) : ℂ)) 1 x := by
      have := ((hasDerivAt_id x).sub_const (k : ℝ)).ofReal_comp
      simpa using this
    have hd2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x :=
      cpow_ofReal_deriv hx_pos (-s)
    have hd3 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s) / (1 - s))
        (((1 - s) * (x : ℂ) ^ ((1 - s) - 1)) / (1 - s)) x :=
      (cpow_ofReal_deriv hx_pos (1 - s)).div_const (1 - s)
    have hd := (hd1.mul hd2).sub hd3
    apply hd.congr_deriv
    have hpow1 : (1 - s) - 1 = -s := by ring
    have hpow2 : -s - 1 = -(s + 1) := by ring
    rw [hpow1, hpow2, mul_div_cancel_left₀ _ hs1']
    ring
  have hint : IntervalIntegrable
      (fun x : ℝ => -s * ((((x - (k : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))))
      volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hk_le]
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hk_pos hx.1
    have hmem : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx_pos)
    have hc1 : ContinuousAt (fun t : ℝ => ((t - (k : ℝ) : ℝ) : ℂ)) x := by fun_prop
    have hc2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) x :=
      (continuousAt_cpow_const hmem).comp Complex.continuous_ofReal.continuousAt
    exact (continuousAt_const.mul (hc1.mul hc2)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc]
  dsimp [G, emTerm]
  have h1 : (((k + 1 : ℕ) : ℝ) - (k : ℝ)) = 1 := by push_cast; ring
  have h2 : ((k : ℝ) - (k : ℝ)) = 0 := sub_self _
  rw [h1, h2]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, zero_sub, sub_neg_eq_add]
  have hs_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hneg : 1 - s = -(s - 1) := by ring
  rw [hneg]
  field_simp [hs_ne]
  ring

private lemma norm_emTerm_le_rpow {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs1 : s ≠ 1) (hre : 0 < s.re) :
    ‖emTerm k s‖ ≤ ‖s‖ * ((k : ℝ) ^ (-s.re) - ((k + 1 : ℕ) : ℝ) ^ (-s.re)) / s.re := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  rw [emTerm_eq_integral hk hs1, norm_mul, norm_neg]
  have hbound : ∀ x ∈ Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      ‖(((x - (k : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))‖ ≤ x ^ (-s.re - 1) := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hk_pos hx.1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have habs : |x - (k : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [hx.1])]
      have hx2 : x ≤ (k : ℝ) + 1 := by simpa using hx.2
      linarith
    have hre_eq : (-(s + 1)).re = -s.re - 1 := by simp; ring
    rw [hre_eq]
    calc |x - (k : ℝ)| * x ^ (-s.re - 1)
        ≤ 1 * x ^ (-s.re - 1) := mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg hx_pos.le _)
      _ = x ^ (-s.re - 1) := one_mul _
  have hint_rhs : IntervalIntegrable (fun x : ℝ => x ^ (-s.re - 1)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hk_le]
    intro x hx
    exact (Real.continuousAt_rpow_const x (-s.re - 1) (Or.inl (lt_of_lt_of_le hk_pos hx.1).ne')).continuousWithinAt
  have hint_norm :
      ‖∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (((x - (k : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))‖ ≤
        ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-s.re - 1) :=
    intervalIntegral.norm_integral_le_of_norm_le hk_le (ae_of_all _ hbound) hint_rhs
  have hint_val :
      (∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-s.re - 1)) =
        ((k : ℝ) ^ (-s.re) - ((k + 1 : ℕ) : ℝ) ^ (-s.re)) / s.re := by
    have hr : -1 < -s.re - 1 ∨ (-s.re - 1) ≠ -1 ∧ (0 : ℝ) ∉ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      right
      refine ⟨by linarith, ?_⟩
      rw [Set.uIcc_of_le hk_le]
      intro h0
      linarith [h0.1]
    rw [integral_rpow hr]
    have hpow : -s.re - 1 + 1 = -s.re := by ring
    rw [hpow]
    have hsre : s.re ≠ 0 := hre.ne'
    field_simp [hsre]
    ring
  rw [hint_val] at hint_norm
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hint_norm (norm_nonneg s)

private lemma norm_emTerm_le_simple {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs1 : s ≠ 1) (hre : 0 < s.re) :
    ‖emTerm k s‖ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  rw [emTerm_eq_integral hk hs1, norm_mul, norm_neg]
  have hbound : ∀ x ∈ Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      ‖(((x - (k : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))‖ ≤ (k : ℝ) ^ (-s.re - 1) := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hk_pos hx.1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have habs : |x - (k : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [hx.1])]
      have hx2 : x ≤ (k : ℝ) + 1 := by simpa using hx.2
      linarith
    have hre_eq : (-(s + 1)).re = -s.re - 1 := by simp; ring
    rw [hre_eq]
    have hmono : x ^ (-s.re - 1) ≤ (k : ℝ) ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos hk_pos hx.1.le (by linarith)
    calc |x - (k : ℝ)| * x ^ (-s.re - 1)
        ≤ 1 * (k : ℝ) ^ (-s.re - 1) :=
          mul_le_mul habs hmono (Real.rpow_nonneg hx_pos.le _) (by norm_num)
      _ = (k : ℝ) ^ (-s.re - 1) := one_mul _
  have hint_norm :
      ‖∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (((x - (k : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))‖ ≤
        (k : ℝ) ^ (-s.re - 1) * |((k + 1 : ℕ) : ℝ) - (k : ℝ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => by
      rw [Set.uIoc_of_le hk_le] at hx; exact hbound x hx)
  have hlen : |((k + 1 : ℕ) : ℝ) - (k : ℝ)| = 1 := by
    have : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [this, abs_one]
  rw [hlen, mul_one] at hint_norm
  exact mul_le_mul_of_nonneg_left hint_norm (norm_nonneg s)

private lemma norm_nat_cpow {k : ℕ} (hk : 0 < k) (z : ℂ) :
    ‖(k : ℂ) ^ z‖ = (k : ℝ) ^ z.re := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]

private lemma tendsto_N_add (N : ℕ) : Tendsto (fun M : ℕ => ((N + M : ℕ) : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun M : ℕ => N + M) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat N
  exact tendsto_natCast_atTop_atTop.comp h1

private lemma hasSum_telescope_rpow {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    HasSum (fun j : ℕ => ((N + j : ℕ) : ℝ) ^ (-α) - ((N + j + 1 : ℕ) : ℝ) ^ (-α))
      ((N : ℝ) ^ (-α)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ M : ℕ,
        (∑ j ∈ Finset.range M, (((N + j : ℕ) : ℝ) ^ (-α) - ((N + j + 1 : ℕ) : ℝ) ^ (-α))) =
          (N : ℝ) ^ (-α) - ((N + M : ℕ) : ℝ) ^ (-α) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        have : N + (M + 1) = N + M + 1 := by omega
        rw [this]
        ring
    simp_rw [hpart]
    have hlim : Tendsto (fun M : ℕ => ((N + M : ℕ) : ℝ) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα).comp (tendsto_N_add N)
    simpa using tendsto_const_nhds.sub hlim
  · intro j
    have hpos : (0 : ℝ) < ((N + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : ((N + j : ℕ) : ℝ) ≤ ((N + j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (N + j)
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hpos hle (by linarith))

private lemma em_eq_zeta_of_one_lt_re {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)) +
      (N : ℂ) ^ (1 - s) / (s - 1) +
      ∑' j : ℕ, emTerm (N + j) s := by
  have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
  have hre0 : 0 < s.re := by linarith
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hterm_eq : ∀ n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ s = ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    intro n
    rw [one_div, ← Complex.cpow_neg]
    congr 1
    push_cast; ring
  simp_rw [hterm_eq] at hzeta
  have hsumm_all : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
    have h1 : Summable (fun n : ℕ => ‖((n + 1 : ℕ) : ℂ) ^ (-s)‖) := by
      have hrew : (fun n : ℕ => ‖((n + 1 : ℕ) : ℂ) ^ (-s)‖) =
          (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s.re)) := by
        ext n
        rw [norm_nat_cpow (Nat.succ_pos n)]; simp
      rw [hrew]
      exact (Real.summable_nat_rpow.mpr (by linarith)).comp_injective Nat.succ_injective
    exact h1.of_norm
  have hsplit := hsumm_all.sum_add_tsum_nat_add N
  have hsumm_tail : Summable (fun j : ℕ => ((N + j + 1 : ℕ) : ℂ) ^ (-s)) :=
    hsumm_all.comp_injective (fun _ _ h => Nat.add_left_cancel h)
  have hsumm_em : Summable (fun j : ℕ => emTerm (N + j) s) := by
    have hdom : Summable (fun j : ℕ => ‖s‖ * (((N + j : ℕ) : ℝ) ^ (-s.re) - ((N + j + 1 : ℕ) : ℝ) ^ (-s.re)) / s.re) :=
      ((hasSum_telescope_rpow hN hre0).summable.mul_left ‖s‖).div_const s.re
    exact Summable.of_norm_bounded hdom (fun j => norm_emTerm_le_rpow (by omega) hs1 hre0)
  have hpart_em : ∀ M : ℕ,
      (∑ j ∈ Finset.range M, emTerm (N + j) s) =
        (∑ j ∈ Finset.range M, ((N + j + 1 : ℕ) : ℂ) ^ (-s)) -
        ((N : ℂ) ^ (1 - s) - ((N + M : ℕ) : ℂ) ^ (1 - s)) / (s - 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      unfold emTerm
      have h1 : N + (M + 1) = N + M + 1 := by omega
      rw [h1]
      ring
  have hlim_em : Tendsto (fun M : ℕ => ∑ j ∈ Finset.range M, emTerm (N + j) s) atTop
      (𝓝 (∑' j : ℕ, emTerm (N + j) s)) :=
    hsumm_em.hasSum.tendsto_sum_nat
  have hlim_tail : Tendsto (fun M : ℕ => ∑ j ∈ Finset.range M, ((N + j + 1 : ℕ) : ℂ) ^ (-s)) atTop
      (𝓝 (∑' j : ℕ, ((N + j + 1 : ℕ) : ℂ) ^ (-s))) :=
    hsumm_tail.hasSum.tendsto_sum_nat
  have hlim_rem : Tendsto (fun M : ℕ => ((N + M : ℕ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrew : (fun M : ℕ => ‖((N + M : ℕ) : ℂ) ^ (1 - s)‖) =
        (fun M : ℕ => ((N + M : ℕ) : ℝ) ^ (-(s.re - 1))) := by
      ext M
      rw [norm_nat_cpow (by omega)]
      congr 1; simp
    rw [hrew]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp (tendsto_N_add N)
  have hlim_rhs : Tendsto (fun M : ℕ =>
      (∑ j ∈ Finset.range M, ((N + j + 1 : ℕ) : ℂ) ^ (-s)) -
      ((N : ℂ) ^ (1 - s) - ((N + M : ℕ) : ℂ) ^ (1 - s)) / (s - 1)) atTop
      (𝓝 ((∑' j : ℕ, ((N + j + 1 : ℕ) : ℂ) ^ (-s)) - (N : ℂ) ^ (1 - s) / (s - 1))) := by
    simpa using hlim_tail.sub ((tendsto_const_nhds.sub hlim_rem).div_const (s - 1))
  have htsum_eq : (∑' j : ℕ, emTerm (N + j) s) =
      (∑' j : ℕ, ((N + j + 1 : ℕ) : ℂ) ^ (-s)) - (N : ℂ) ^ (1 - s) / (s - 1) := by
    refine tendsto_nhds_unique hlim_em ?_
    simpa only [hpart_em] using hlim_rhs
  have htail_shift : (∑' j : ℕ, ((N + j + 1 : ℕ) : ℂ) ^ (-s)) =
      ∑' j : ℕ, (((j + N) + 1 : ℕ) : ℂ) ^ (-s) := by
    congr 1; ext j
    have : N + j + 1 = j + N + 1 := by omega
    rw [this]
  rw [hzeta, ← hsplit, htsum_eq, ← htail_shift]
  ring

private lemma differentiableOn_const_cpow {k : ℕ} (hk : 1 ≤ k) (U : Set ℂ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun w : ℂ => (k : ℂ) ^ (f w)) U := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro w hw
  exact ((hf w hw).const_cpow (Or.inl hk0))

private lemma em_eq_zeta_on_rect {T : ℝ} (hT : 1000 ≤ T) {N : ℕ} (hN : 1 ≤ N)
    {σ : ℝ} (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 2) :
    riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I) =
      (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + (T : ℂ) * Complex.I))) +
      (N : ℂ) ^ (1 - ((σ : ℂ) + (T : ℂ) * Complex.I)) / (((σ : ℂ) + (T : ℂ) * Complex.I) - 1) +
      ∑' j : ℕ, emTerm (N + j) ((σ : ℂ) + (T : ℂ) * Complex.I) := by
  let U : Set ℂ := {w : ℂ | (1 / 4 < w.re ∧ w.re < 3) ∧ (1 / 2 < w.im ∧ w.im < T + 1)}
  have hU_open : IsOpen U :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩⟩
    rcases hy with ⟨⟨hy1, hy2⟩, ⟨hy3, hy4⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    all_goals
      simp only [add_re, add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · nlinarith
  have hU_pre : IsPreconnected U := hU_conv.isPreconnected
  have hU_ne1 : ∀ w ∈ U, w ≠ 1 := by
    intro w hw h1
    have := congrArg Complex.im h1
    simp at this
    linarith [hw.2.1]
  have hζ_diff : DifferentiableOn ℂ riemannZeta U :=
    fun w hw => (differentiableAt_riemannZeta (hU_ne1 w hw)).differentiableWithinAt
  have hζ_an : AnalyticOnNhd ℂ riemannZeta U := hζ_diff.analyticOnNhd hU_open
  let g : ℂ → ℂ := fun w =>
    (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-w)) +
    (N : ℂ) ^ (1 - w) / (w - 1) +
    ∑' j : ℕ, emTerm (N + j) w
  have htsum_diff : DifferentiableOn ℂ (fun w : ℂ => ∑' j : ℕ, emTerm (N + j) w) U := by
    have hexp : -(5 / 4 : ℝ) < -1 := by norm_num
    have h1 : Summable (fun k : ℕ => (k : ℝ) ^ (-(5 / 4 : ℝ))) :=
      Real.summable_nat_rpow.mpr hexp
    have hsumm_b : Summable (fun j : ℕ => (T + 4) * ((N + j : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))) :=
      (h1.comp_injective (fun _ _ h => Nat.add_left_cancel h)).mul_left (T + 4)
    refine differentiableOn_tsum_of_summable_norm hsumm_b ?_ hU_open ?_
    · intro j
      have hsub1 : DifferentiableOn ℂ (fun w : ℂ => w - 1) U :=
        differentiableOn_id.sub (differentiableOn_const 1)
      have h1' := differentiableOn_const_cpow (k := N + j + 1) (by omega) U differentiableOn_id.neg
      have h2' := differentiableOn_const_cpow (k := N + j) (by omega) U
        ((differentiableOn_const 1).sub differentiableOn_id)
      have h3' := differentiableOn_const_cpow (k := N + j + 1) (by omega) U
        ((differentiableOn_const 1).sub differentiableOn_id)
      exact h1'.sub ((h2'.sub h3').div hsub1 (fun w hw => sub_ne_zero.mpr (hU_ne1 w hw)))
    · intro j w hw
      have hre : 0 < w.re := by linarith [hw.1.1]
      have hw_norm : ‖w‖ ≤ T + 4 := by
        have h1' : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        rw [abs_of_pos hre, abs_of_pos (by linarith [hw.2.1])] at h1'
        linarith [hw.1.2, hw.2.2]
      have hle := norm_emTerm_le_simple (k := N + j) (by omega) (hU_ne1 w hw) hre
      have hge1 : (1 : ℝ) ≤ ((N + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + j)
      have hrpow : ((N + j : ℕ) : ℝ) ^ (-w.re - 1) ≤ ((N + j : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [hw.1.1])
      exact hle.trans (mul_le_mul hw_norm hrpow (Real.rpow_nonneg (by positivity) _) (by linarith))
  have hg_diff : DifferentiableOn ℂ g U := by
    have hfin : DifferentiableOn ℂ (fun w : ℂ => ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-w)) U :=
      DifferentiableOn.fun_sum fun n _ =>
        differentiableOn_const_cpow (k := n + 1) (by omega) U differentiableOn_id.neg
    have hmid : DifferentiableOn ℂ (fun w : ℂ => (N : ℂ) ^ (1 - w) / (w - 1)) U :=
      (differentiableOn_const_cpow hN U ((differentiableOn_const 1).sub differentiableOn_id)).div
        (differentiableOn_id.sub (differentiableOn_const 1)) (fun w hw => sub_ne_zero.mpr (hU_ne1 w hw))
    exact (hfin.add hmid).add htsum_diff
  have hg_an : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
  set z0 : ℂ := (2 : ℂ) + (T : ℂ) * Complex.I
  have hz0_U : z0 ∈ U := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [z0] <;> linarith
  have hev : riemannZeta =ᶠ[𝓝 z0] g := by
    let V : Set ℂ := {w : ℂ | 1 < w.re}
    have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
    have hz0_V : z0 ∈ V := by simp [V, z0]
    filter_upwards [hV_open.mem_nhds hz0_V] with w hw
    exact em_eq_zeta_of_one_lt_re hN hw
  have heq : Set.EqOn riemannZeta g U :=
    hζ_an.eqOn_of_preconnected_of_eventuallyEq hg_an hU_pre hz0_U hev
  have hs_U : (σ : ℂ) + (T : ℂ) * Complex.I ∈ U := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith
  exact heq hs_U

private lemma sum_inv_sqrt_le (N : ℕ) :
    (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hsq1_pos : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hN1_pos
    have hsq0_le : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)
    have hrpow : ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt ((N + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_neg hN1_pos.le, ← Real.sqrt_eq_rpow, one_div]
    rw [hrpow]
    have hstep : 1 / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) := by
      rw [div_le_iff₀ hsq1_pos]
      have hsq_diff : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (N : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt hN1_pos.le, Real.sq_sqrt (Nat.cast_nonneg N)]
        push_cast; ring
      nlinarith [hsq_diff, hsq0_le, Real.sqrt_nonneg (N : ℝ)]
    linarith

private lemma norm_zeta_le_six_sqrt {T σ : ℝ} (hT : 1000 ≤ T) (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 2) :
    ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ 6 * Real.sqrt T := by
  set s : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I
  set N : ℕ := ⌊T⌋₊
  have hN_ge : (999 : ℝ) ≤ (N : ℝ) := by
    have h1 : T - 1 < (N : ℝ) := Nat.sub_one_lt_floor T
    linarith
  have hN_le : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = T := by simp [s]
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp [s] at this
    linarith
  have hre0 : 0 < s.re := by linarith
  rw [em_eq_zeta_on_rect hT hN1 hσ1 hσ2]
  have htri1 := norm_add_le
    ((∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1))
    (∑' j : ℕ, emTerm (N + j) s)
  have htri2 := norm_add_le
    (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s))
    ((N : ℂ) ^ (1 - s) / (s - 1))
  have hterm1 : ‖∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ 2 * Real.sqrt T := by
    calc ‖∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.range N, ‖((n + 1 : ℕ) : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          rw [norm_nat_cpow (Nat.succ_pos n)]
          have : (-s).re = -σ := by simp [s]
          rw [this]
          exact Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
      _ ≤ 2 * Real.sqrt (N : ℝ) := sum_inv_sqrt_le N
      _ ≤ 2 * Real.sqrt T := by gcongr
  have hterm2 : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 1 := by
    rw [norm_div, norm_nat_cpow (by omega)]
    have hre_eq : (1 - s).re = 1 - σ := by simp [s]
    rw [hre_eq]
    have hnum : (N : ℝ) ^ (1 - σ) ≤ Real.sqrt T := by
      calc (N : ℝ) ^ (1 - σ)
          ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = Real.sqrt (N : ℝ) := (Real.sqrt_eq_rpow _).symm
        _ ≤ Real.sqrt T := Real.sqrt_le_sqrt hN_le
    have hden : T ≤ ‖s - 1‖ := by
      have := Complex.abs_im_le_norm (s - 1)
      have him : (s - 1).im = T := by simp [s]
      rw [him, abs_of_pos (by linarith)] at this
      exact this
    have hsq_le : Real.sqrt T ≤ T := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    rw [div_le_one (by linarith)]
    exact hnum.trans (hsq_le.trans hden)
  have hterm3 : ‖∑' j : ℕ, emTerm (N + j) s‖ ≤ 3 * Real.sqrt T := by
    have hdom : Summable (fun j : ℕ => ‖s‖ * (((N + j : ℕ) : ℝ) ^ (-s.re) - ((N + j + 1 : ℕ) : ℝ) ^ (-s.re)) / s.re) :=
      ((hasSum_telescope_rpow hN1 hre0).summable.mul_left ‖s‖).div_const s.re
    have hsum_bd : ‖∑' j : ℕ, emTerm (N + j) s‖ ≤
        ∑' j : ℕ, (‖s‖ * (((N + j : ℕ) : ℝ) ^ (-s.re) - ((N + j + 1 : ℕ) : ℝ) ^ (-s.re)) / s.re) := by
      calc ‖∑' j : ℕ, emTerm (N + j) s‖
          ≤ ∑' j : ℕ, ‖emTerm (N + j) s‖ :=
            norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
              (fun j => norm_emTerm_le_rpow (by omega) hs1 hre0) hdom)
        _ ≤ _ :=
            Summable.tsum_le_tsum (fun j => norm_emTerm_le_rpow (by omega) hs1 hre0)
              (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
                (fun j => norm_emTerm_le_rpow (by omega) hs1 hre0) hdom) hdom
    have htsum_val :
        (∑' j : ℕ, (‖s‖ * (((N + j : ℕ) : ℝ) ^ (-s.re) - ((N + j + 1 : ℕ) : ℝ) ^ (-s.re)) / s.re)) =
          ‖s‖ * (N : ℝ) ^ (-σ) / σ := by
      rw [tsum_div_const, tsum_mul_left, (hasSum_telescope_rpow hN1 hre0).tsum_eq, hs_re]
    rw [htsum_val] at hsum_bd
    have hs_norm : ‖s‖ ≤ (1002 / 1000 : ℝ) * T := by
      have h1 := Complex.norm_le_abs_re_add_abs_im s
      rw [hs_re, hs_im, abs_of_pos (by linarith), abs_of_pos (by linarith)] at h1
      linarith
    have hN_rpow : (N : ℝ) ^ (-σ) ≤ 1 / Real.sqrt (N : ℝ) := by
      calc (N : ℝ) ^ (-σ)
          ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 1 / Real.sqrt (N : ℝ) := by rw [Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow, one_div]
    have hsqN_ge : (99 / 100 : ℝ) * Real.sqrt T ≤ Real.sqrt (N : ℝ) := by
      have hN_99 : (99 / 100 : ℝ) ^ 2 * T ≤ (N : ℝ) := by
        have h1 : T - 1 < (N : ℝ) := Nat.sub_one_lt_floor T
        nlinarith
      calc (99 / 100 : ℝ) * Real.sqrt T
          = Real.sqrt ((99 / 100 : ℝ) ^ 2 * T) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hN_99
    have hsqT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
    have hcomb : ‖s‖ * (N : ℝ) ^ (-σ) / σ ≤ 3 * Real.sqrt T := by
      calc ‖s‖ * (N : ℝ) ^ (-σ) / σ
          ≤ ((1002 / 1000 : ℝ) * T) * (1 / Real.sqrt (N : ℝ)) / (1 / 2 : ℝ) := by
            have hnum := mul_le_mul hs_norm hN_rpow (Real.rpow_nonneg hN_pos.le _) (by positivity)
            exact div_le_div₀ (by positivity) hnum (by norm_num) hσ1
        _ = (2004 / 1000 : ℝ) * T / Real.sqrt (N : ℝ) := by ring
        _ ≤ (2004 / 1000 : ℝ) * T / ((99 / 100 : ℝ) * Real.sqrt T) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsqN_ge
        _ = ((2004 / 1000 : ℝ) / (99 / 100 : ℝ)) * Real.sqrt T := by
            field_simp [hsqT_pos.ne']
            rw [Real.sq_sqrt (by linarith)]
        _ ≤ 3 * Real.sqrt T := by nlinarith
    exact hsum_bd.trans hcomb
  have h1_le_sq : (1 : ℝ) ≤ Real.sqrt T := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  linarith

theorem main_H2 :
    ∀ T : ℝ, 1000 ≤ T →
      (∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖) ≤
        4 + (3 / 4 : ℝ) * Real.log T := by
  intro T hT
  have hT_pos : 0 < T := by linarith
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  by_cases hint : IntervalIntegrable
      (fun σ : ℝ => Real.log ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖)
      volume (1 / 2 : ℝ) 2
  · have hpt : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2,
        Real.log ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤
          Real.log 6 + (1 / 2 : ℝ) * Real.log T := by
      intro σ hσ
      have hbd := norm_zeta_le_six_sqrt hT hσ.1 hσ.2
      have hlog_rhs : Real.log (6 * Real.sqrt T) = Real.log 6 + (1 / 2 : ℝ) * Real.log T := by
        rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hT_pos).ne', Real.log_sqrt hT_pos.le]
        ring
      rw [← hlog_rhs]
      rcases eq_or_lt_of_le (norm_nonneg (riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I))) with h0 | hpos
      · rw [← h0, Real.log_zero]
        exact Real.log_nonneg (by
          have : (1 : ℝ) ≤ Real.sqrt T := by
            rw [Real.le_sqrt (by norm_num) hT_pos.le]; linarith
          linarith)
      · exact Real.log_le_log hpos hbd
    have hmon := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 2)
      hint intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmon
    have hlog6 : Real.log 6 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (2.71 : ℝ) ^ 2 ≤ Real.exp 2 := by
        rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
        exact pow_le_pow_left₀ (by norm_num) he 2
      norm_num at h2
      linarith
    linarith
  · rw [intervalIntegral.integral_undef hint]
    linarith

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1.H2 :=
  OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2.main_H2
