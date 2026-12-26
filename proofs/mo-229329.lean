import OMAStatements.S_mo_229329

open scoped unitInterval ContDiff
open OMA.S_mo_229329

theorem OMA.solution : type_of% @OMA.S_mo_229329.main := by
  constructor
  · intro m d diffusion x W t
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n q h0 hn
      rw [← map_sum, Finset.sum_range_sub (fun i => W (q i)), hn, h0]
      rfl
    · exact hasFDerivAt_const x W
    · exact hasFDerivAt_id x
    · exact ((diffusion x).comp (increment t)).hasFDerivAt.const_add x
    · intro diffusion' hd
      exact (hasFDerivAt_id x).add
        ((ContinuousLinearMap.apply ℝ (Vec d) (increment t W)).hasFDerivAt.comp x hd)
  · let H : Path 0 := ⟨fun s => (s : ℝ) • (1 : Vec 0), by fun_prop⟩
    refine ⟨fun _ => 0, H, contDiff_const, ⟨0, le_rfl, ?_⟩, ?_, ?_⟩
    · intro x
      simp
    · intro s
      rw [intervalIntegral.integral_const, sub_zero]
      rfl
    · intro x W
      unfold picardOne
      simp [H]
