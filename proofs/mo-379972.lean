import OMAStatements.S_mo_379972
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379972.main := by
  intro k V G _ _ _ _ _ m M U actionMap
  have h1 : ∀ u ∈ U, ∀ i v, v ∈ M.W (i + 1) → actionMap u v - v ∈ M.W i := by
    intro u hu i v hv
    have h := M.tate_gr u i v hv
    have hc : M.chi u = 1 := hu
    rw [hc, one_zpow, Units.val_one, one_smul] at h
    exact h
  have h2 : ∀ u ∈ U, ∀ i v, v ∈ M.W i →
      (actionMap u - (1 : Module.End k V)) v ∈ M.W (i - 1) := by
    intro u hu i v hv
    cases i with
    | zero =>
      rw [M.base, Submodule.mem_bot] at hv
      rw [hv, map_zero]
      exact Submodule.zero_mem _
    | succ i => exact h1 u hu i v hv
  have h3 : ∀ u ∈ U, ∀ r i v, v ∈ M.W i →
      ((actionMap u - (1 : Module.End k V)) ^ r) v ∈ M.W (i - r) := by
    intro u hu r
    induction r with
    | zero => intro i v hv; simpa using hv
    | succ r ih =>
      intro i v hv
      rw [pow_succ', Module.End.mul_apply, ← Nat.sub_sub]
      exact h2 u hu _ _ (ih i v hv)
  refine ⟨MonoidHom.normal_ker M.chi, h1, h3, ?_, ?_, ?_⟩
  · intro u hu
    ext v
    have h := h3 u hu (m + 1) (m + 1) v (by rw [M.top]; exact Submodule.mem_top)
    rw [Nat.sub_self, M.base, Submodule.mem_bot] at h
    exact h
  · intro u₁ hu₁ u₂ hu₂ i v hv
    exact h2 u₁ hu₁ _ _ (h2 u₂ hu₂ i v hv)
  · exact ⟨QuotientGroup.kerLift M.chi, QuotientGroup.kerLift_injective M.chi, fun g => rfl⟩
