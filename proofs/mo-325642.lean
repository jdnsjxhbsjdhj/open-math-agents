import OMAStatements.S_mo_325642
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_325642 Filter Topology

lemma norm_flow (e t : ℝ) (z : ℂ) : ‖flow e t z‖ = Real.exp (e * t) * ‖z‖ := by
  unfold flow
  rw [norm_mul, Complex.norm_exp]
  simp

lemma mem_disc (z : ℂ) : z ∈ Disc ↔ ‖z‖ ≤ 1 := by
  simp [Disc]

lemma field_diff (e : ℝ) (z : ℂ) : field e z - field 0 z = (e : ℂ) * z := by
  unfold field
  push_cast
  ring

lemma no_homeo (e : ℝ) (he : e ≠ 0) : ¬ ∃ h : Disc ≃ₜ Disc, ∀ z w : Disc,
    Reach 0 z w ↔ Reach e (h z) (h w) := by
  rintro ⟨h, H⟩
  have h1 : (1 : ℂ) ∈ Disc := by rw [mem_disc]; simp
  have h0 : (0 : ℂ) ∈ Disc := by rw [mem_disc]; simp
  have hle : ∀ (z : Disc) (s : ℝ), e * s ≤ 0 → flow e s z ∈ Disc := by
    intro z s hs
    rw [mem_disc, norm_flow]
    exact mul_le_one₀ (Real.exp_le_one_iff.mpr hs) (norm_nonneg _) ((mem_disc _).1 z.2)
  have hneg : ∀ n : ℕ, e * (-e * n) ≤ 0 := by
    intro n
    have : 0 ≤ e * e * n := mul_nonneg (mul_self_nonneg e) (Nat.cast_nonneg n)
    linarith
  let z : Disc := h ⟨1, h1⟩
  let u : ℕ → Disc := fun n => ⟨flow e (-e * n) z, hle z _ (hneg n)⟩
  have hu : Tendsto u atTop (𝓝 ⟨0, h0⟩) := by
    rw [tendsto_subtype_rng, tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun n : ℕ => Real.exp (e * (-e * n)) * ‖(z : ℂ)‖) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => (e * e) * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop (mul_self_pos.mpr he)
      have h4 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h3).mul_const ‖(z : ℂ)‖
      rw [zero_mul] at h4
      refine h4.congr fun n => ?_
      simp only [Function.comp]
      congr 2
      ring
    exact h2.congr fun n => (norm_flow _ _ _).symm
  have hn : ∀ n, ‖((h.symm (u n) : Disc) : ℂ)‖ = 1 := by
    intro n
    have hr : Reach 0 (⟨1, h1⟩ : Disc) (h.symm (u n)) := by
      rw [H, h.apply_symm_apply]
      refine ⟨-e * n, rfl, fun s hs => hle z s ?_⟩
      have h5 : e * s ∈ Set.uIcc (e * 0) (e * (-e * n)) := by
        rw [← Set.image_const_mul_uIcc]
        exact Set.mem_image_of_mem _ hs
      rw [mul_zero, Set.uIcc_of_ge (hneg n)] at h5
      exact h5.2
    obtain ⟨t, ht, -⟩ := hr
    rw [ht, norm_flow]
    simp
  have hp : ‖((h.symm ⟨0, h0⟩ : Disc) : ℂ)‖ = 1 := by
    have hc : Continuous fun x : Disc => ‖((h.symm x : Disc) : ℂ)‖ :=
      (continuous_subtype_val.comp h.symm.continuous).norm
    have h6 := (hc.tendsto ⟨0, h0⟩).comp hu
    refine tendsto_nhds_unique h6 ?_
    exact tendsto_const_nhds.congr fun n => (hn n).symm
  generalize hpd : h.symm ⟨0, h0⟩ = p at hp
  have hhp : h p = ⟨0, h0⟩ := by rw [← hpd, h.apply_symm_apply]
  have hq : -(p : ℂ) ∈ Disc := by rw [mem_disc, norm_neg, hp]
  have hr : Reach 0 p (⟨-p, hq⟩ : Disc) := by
    refine ⟨Real.pi, ?_, fun s _ => ?_⟩
    · simp [flow, mul_comm Complex.I, Complex.exp_pi_mul_I]
    · rw [mem_disc, norm_flow, hp]
      simp
  rw [H, hhp] at hr
  obtain ⟨t, ht, -⟩ := hr
  have h7 : h ⟨-p, hq⟩ = h p := by
    rw [hhp]
    apply Subtype.ext
    rw [ht]
    simp [flow]
  have h8 : -(p : ℂ) = p := congrArg Subtype.val (h.injective h7)
  have h9 : (p : ℂ) = 0 := self_eq_neg.mp h8.symm
  rw [h9] at hp
  simp at hp

end OMA_Helpers

open OMA.S_mo_325642 in
theorem OMA.solution : type_of% @OMA.S_mo_325642.main := by
  refine ⟨?_, ?_, ?_, ?_, OMA_Helpers.no_homeo⟩
  · intro e t z
    have h1 : HasDerivAt (fun s : ℝ => ((e : ℂ) + Complex.I) * (s : ℂ))
        (((e : ℂ) + Complex.I) * 1) t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul _
    have h2 : HasDerivAt (fun s : ℝ => flow e s z)
        (Complex.exp (((e : ℂ) + Complex.I) * (t : ℂ)) * (((e : ℂ) + Complex.I) * 1) * z) t :=
      h1.cexp.mul_const z
    have h3 : field e (flow e t z) =
        Complex.exp (((e : ℂ) + Complex.I) * (t : ℂ)) * (((e : ℂ) + Complex.I) * 1) * z := by
      unfold flow field
      ring
    rw [h3]
    exact h2
  · intro e z
    simp [flow]
  · intro e z w
    rw [OMA_Helpers.field_diff, OMA_Helpers.field_diff, ← mul_sub, norm_mul]
    simp
  · intro e z hz
    rw [OMA_Helpers.field_diff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg e) ((OMA_Helpers.mem_disc z).1 hz)
