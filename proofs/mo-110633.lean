import OMAStatements.S_mo_110633
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_110633.main := by
  have p1 : ∀ (X : Type) [TopologicalSpace X] (u v : X → ℝ),
      LowerSemicontinuous u → UpperSemicontinuous v →
      IsOpen {x : X | v x < u x} := by
    intro X _ u v hu hv
    have hl : LowerSemicontinuous (fun x => u x - v x) := by
      have : LowerSemicontinuous (fun x => -v x) := hv.neg
      simpa [sub_eq_add_neg] using hu.add this
    have := hl.isOpen_preimage 0
    simpa [Set.preimage, sub_pos] using this
  refine ⟨fun X _ u v hu hv => ⟨p1 X u v hu hv, fun x hx => max_eq_left (le_of_lt hx)⟩,
    fun X _ u v uk hk hv hle => ⟨fun k => p1 X (uk k) v (hk k).lowerSemicontinuous hv, ?_⟩, ?_⟩
  · intro x hx
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro k
    exact lt_of_lt_of_le hx (hle k x)
  · refine ⟨Set.indicator {0} 1, 0, ?_, continuous_const.upperSemicontinuous, ?_⟩
    · exact isClosed_singleton.upperSemicontinuous_indicator (y := (1:ℝ)) zero_le_one
    · have : {x : ℝ | (0 : ℝ → ℝ) x < Set.indicator {0} 1 x} = {0} := by
        ext x
        by_cases hx : x = 0 <;> simp [hx, Set.indicator]
      rw [this]
      exact not_isOpen_singleton 0
