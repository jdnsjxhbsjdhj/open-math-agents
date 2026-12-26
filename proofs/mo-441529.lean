import OMAStatements.S_mo_441529
import Mathlib

open OMA.S_mo_441529

theorem OMA.solution : type_of% @OMA.S_mo_441529.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Asymptotic bigness from Demailly Morse inequality
    intro h0 h1 r c n hc hh1 hineq hlim
    have hlt : ∀ᶠ k : ℕ in Filter.atTop, r k / (k : ℝ) ^ n < c / 2 :=
      hlim.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hlt, Filter.eventually_ge_atTop 1] with k hk hk1
    have hkn : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk1) n
    have hr : r k < (c / 2) * (k : ℝ) ^ n := (div_lt_iff₀ hkn).mp hk
    linarith [hh1 k, hineq k]
  · -- (2) Positivity of curvature integral away from a measure-zero set
    intro n U f hU hvol hint hnn hnull
    have hnn_ae : 0 ≤ᶠ[MeasureTheory.ae (MeasureTheory.volume.restrict U)] f :=
      (MeasureTheory.ae_restrict_iff' hU).mpr (Filter.Eventually.of_forall hnn)
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn_ae hint]
    have hsub : U \ {x ∈ U | f x = 0} ⊆ Function.support f ∩ U := by
      rintro x ⟨hxU, hx0⟩
      exact ⟨fun hf0 => hx0 ⟨hxU, hf0⟩, hxU⟩
    have hdiff_eq : MeasureTheory.volume (U \ {x ∈ U | f x = 0}) = MeasureTheory.volume U := by
      rw [MeasureTheory.measure_diff_null hnull]
    exact lt_of_lt_of_le (hdiff_eq ▸ hvol) (MeasureTheory.measure_mono hsub)
  · -- (3) (i / 2 pi) * (-i * omega) = omega / (2 pi)
    intro ω
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
    field_simp [hpi]
    rw [Complex.I_sq]; ring
  · -- (4) Kawamata BPF cone step
    intro a b L K C volA hab hL hnef hvol
    have h1 : 0 ≤ (b - a) * L := mul_nonneg (sub_nonneg.mpr hab) hL
    refine ⟨h1, by linarith, by nlinarith [sq_nonneg C]⟩
