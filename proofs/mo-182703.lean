import OMAStatements.S_mo_182703

open OMA.S_mo_182703

namespace OMA.P_mo_182703

theorem primitive (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∃ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ deriv F = g := by
  let F (x : ℝ) := ∫ t in (0 : ℝ)..x, g t
  have hF (x : ℝ) : HasDerivAt F (g x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hg.continuous.intervalIntegrable 0 x)
      (hg.continuous.stronglyMeasurableAtFilter MeasureTheory.volume _) hg.continuous.continuousAt
  have hd : deriv F = g := funext fun x => (hF x).deriv
  refine ⟨F, contDiff_infty_iff_deriv.mpr ⟨fun x => (hF x).differentiableAt, ?_⟩, hd⟩
  rw [hd]
  exact hg

end OMA.P_mo_182703

theorem OMA.solution : type_of% @OMA.S_mo_182703.main := by
  intro g hg
  obtain ⟨G, hG, hdG⟩ := OMA.P_mo_182703.primitive g hg
  obtain ⟨f, hf, hdf⟩ := OMA.P_mo_182703.primitive G hG
  exact ⟨f, hf, hdf ▸ hdG⟩
