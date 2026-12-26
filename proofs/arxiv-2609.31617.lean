import OMAStatements.S_arxiv_2609_31617
import Mathlib.Tactic

namespace Proof_arxiv_2609_31617

end Proof_arxiv_2609_31617

open Proof_arxiv_2609_31617 OMA.S_arxiv_2609_31617
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31617.main := by
  intro I lam σ τ H φ hI_open hI_ord hH hH_pos hlam hσ hτ hστ hφ hODE hφσ hdφσ hφτ hφ_pos
  have hIcc : Set.Icc σ τ ⊆ I := hI_ord.out hσ hτ
  have hH_cont : ContinuousOn H I := hH.continuousOn
  have hH_diff : DifferentiableOn ℝ H I := hH.differentiableOn_one
  have hφ_diff : DifferentiableOn ℝ φ I := hφ.differentiableOn (by simp)
  have hdφ_diff : DifferentiableOn ℝ (deriv φ) I :=
    (hφ.deriv_of_isOpen hI_open le_rfl).differentiableOn_one
  let W : ℝ → ℝ := fun s => deriv φ s ^ 2 - φ s * deriv (deriv φ) s
  let W_alt : ℝ → ℝ := fun s => deriv φ s ^ 2 - φ s * (H s * deriv φ s - lam * φ s)
  let g : ℝ → ℝ := fun s => Real.exp (-∫ t in σ..s, H t) * W s
  have hg_deriv : ∀ s ∈ I, HasDerivAt g
      (-Real.exp (-∫ t in σ..s, H t) * deriv H s * φ s * deriv φ s) s := by
    intro s hs
    have h1 := ((intervalIntegral.integral_hasDerivAt_right
      (hH_cont.mono (hI_ord.uIcc_subset hσ hs)).intervalIntegrable
      ((hH_cont.stronglyMeasurableAtFilter hI_open) s hs)
      (hH_cont.continuousAt (hI_open.mem_nhds hs))).neg).exp
    have h2 : HasDerivAt W (H s * W s - deriv H s * φ s * deriv φ s) s := by
      have hW_alt : HasDerivAt W_alt (2 * deriv φ s * deriv (deriv φ) s -
          (deriv φ s * (H s * deriv φ s - lam * φ s) +
            φ s * (deriv H s * deriv φ s + H s * deriv (deriv φ) s - lam * deriv φ s))) s := by
        have hφ_at := (hφ_diff.differentiableAt (hI_open.mem_nhds hs)).hasDerivAt
        have hdφ_at := (hdφ_diff.differentiableAt (hI_open.mem_nhds hs)).hasDerivAt
        have hH_at := (hH_diff.differentiableAt (hI_open.mem_nhds hs)).hasDerivAt
        have hp := hdφ_at.fun_pow 2
        have hmul := hφ_at.fun_mul ((hH_at.fun_mul hdφ_at).fun_sub (hφ_at.const_mul lam))
        refine (hp.fun_sub hmul).congr_deriv ?_
        norm_num
      have h_eq : W =ᶠ[𝓝 s] W_alt := by
        filter_upwards [hI_open.mem_nhds hs] with y hy
        simp only [W, W_alt]
        have hode := hODE y hy
        have hd2 : deriv (deriv φ) y = H y * deriv φ y - lam * φ y := by linarith
        rw [hd2]
      have hW' := hW_alt.congr_of_eventuallyEq h_eq
      refine hW'.congr_deriv ?_
      have hode := hODE s hs
      have hd2 : deriv (deriv φ) s = H s * deriv φ s - lam * φ s := by linarith
      dsimp only [W]
      rw [hd2]
      ring
    refine (h1.fun_mul h2).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  intro s hs
  change 0 < W s
  by_contra! hW_le
  have hg_cont : ContinuousOn g (Set.Icc σ τ) :=
    fun t ht => (hg_deriv t (hIcc ht)).continuousAt.continuousWithinAt
  obtain ⟨s₁, hs₁_mem, hs₁_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hστ.le) hg_cont
  have hgσ : g σ = 1 := by
    simp [g, W, intervalIntegral.integral_same, hφσ, hdφσ]
  have hgτ : 0 ≤ g τ := by
    simp only [g, W, hφτ, zero_mul, sub_zero]
    positivity
  have hgs_le : g s ≤ 0 := by
    have hexp : 0 ≤ Real.exp (-∫ t in σ..s, H t) := (Real.exp_pos _).le
    exact mul_nonpos_of_nonneg_of_nonpos hexp hW_le
  have hs_Icc : s ∈ Set.Icc σ τ := ⟨hs.1.le, hs.2.le⟩
  obtain ⟨s_star, hs_star_Ioo, hs_star_min, hgs_star_le⟩ :
      ∃ s_star ∈ Set.Ioo σ τ, IsMinOn g (Set.Icc σ τ) s_star ∧ g s_star ≤ 0 := by
    by_cases hlt : g s₁ < 0
    · have hneσ : s₁ ≠ σ := by intro h; rw [h, hgσ] at hlt; linarith
      have hneτ : s₁ ≠ τ := by intro h; rw [h] at hlt; linarith
      exact ⟨s₁, ⟨lt_of_le_of_ne hs₁_mem.1 hneσ.symm, lt_of_le_of_ne hs₁_mem.2 hneτ⟩,
        hs₁_min, hlt.le⟩
    · have hge0 : 0 ≤ g s₁ := not_lt.mp hlt
      have hs₁_le_s : g s₁ ≤ g s := hs₁_min hs_Icc
      have heq : g s = g s₁ := le_antisymm (hgs_le.trans hge0) hs₁_le_s
      refine ⟨s, hs, fun t ht => ?_, hgs_le⟩
      rw [heq]
      exact hs₁_min ht
  have hs_star_I : s_star ∈ I := hIcc ⟨hs_star_Ioo.1.le, hs_star_Ioo.2.le⟩
  have hloc : IsLocalMin g s_star :=
    hs_star_min.isLocalMin (Icc_mem_nhds hs_star_Ioo.1 hs_star_Ioo.2)
  have hderiv0 := hloc.hasDerivAt_eq_zero (hg_deriv s_star hs_star_I)
  have hexp_pos : 0 < Real.exp (-∫ t in σ..s_star, H t) := Real.exp_pos _
  have hdH_pos : 0 < deriv H s_star := hH_pos s_star hs_star_I
  have hφ_star_pos : 0 < φ s_star := hφ_pos s_star hs_star_Ioo
  have hdφ_zero : deriv φ s_star = 0 := by
    rcases mul_eq_zero.mp hderiv0 with hzero | hzero
    · exact absurd hzero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hexp_pos.ne') hdH_pos.ne')
        hφ_star_pos.ne')
    · exact hzero
  have hd2_star : deriv (deriv φ) s_star = -lam * φ s_star := by
    have hode := hODE s_star hs_star_I
    rw [hdφ_zero, mul_zero, sub_zero] at hode
    linarith
  have hW_star_pos : 0 < W s_star := by
    simp only [W, hdφ_zero, hd2_star]
    have hpos : 0 < lam * φ s_star ^ 2 := mul_pos hlam (sq_pos_of_pos hφ_star_pos)
    linarith
  have hg_star_pos : 0 < g s_star := mul_pos hexp_pos hW_star_pos
  linarith
