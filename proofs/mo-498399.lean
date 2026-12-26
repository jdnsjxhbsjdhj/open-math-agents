import OMAStatements.S_mo_498399
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_498399.main := by
  intro K V _ _ _ _ F
  have hE : LinearMap.ker (F - LinearMap.id) = F.eigenspace 1 := by
    ext x
    simp [Module.End.mem_eigenspace_iff, sub_eq_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [← LinearMap.finrank_maxGenEigenspace_eq, hE]
    exact Submodule.finrank_mono Module.End.eigenspace_le_maxGenEigenspace
  · intro W hW hF
    rw [← LinearMap.finrank_maxGenEigenspace_eq]
    obtain ⟨N, hN⟩ : ∃ N : Module.End K V, N = F - LinearMap.id := ⟨_, rfl⟩
    have hN1 : F - 1 = N := hN.symm
    have hNx : ∀ x, N x = F x - x := by
      intro x
      rw [hN]
      rfl
    rw [← hN] at hW hE ⊢
    have key : ∀ x, N (N x) = 0 → N x = 0 := by
      intro x hx
      have hxt : x ∈ LinearMap.ker N ⊔ W := by
        rw [hW.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.mp hxt
      have h2 : N (a + w) ∈ W := by
        rw [map_add, LinearMap.mem_ker.mp ha, zero_add, hNx]
        exact W.sub_mem (hF w hw) hw
      exact Submodule.disjoint_def.mp hW.disjoint _ (LinearMap.mem_ker.mpr hx) h2
    have key2 : ∀ (k : ℕ) (x : V), (N ^ k) x = 0 → N x = 0 := by
      intro k
      induction k with
      | zero =>
        intro x hx
        have hx' : x = 0 := by simpa using hx
        rw [hx', map_zero]
      | succ k ih =>
        intro x hx
        rw [pow_succ, Module.End.mul_apply] at hx
        exact key x (ih _ hx)
    have : F.maxGenEigenspace 1 = LinearMap.ker N := by
      apply le_antisymm
      · intro x hx
        obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace F 1 x).mp hx
        rw [one_smul, hN1] at hk
        exact LinearMap.mem_ker.mpr (key2 k x hk)
      · rw [hE]
        exact Module.End.eigenspace_le_maxGenEigenspace
    rw [this]
  · rw [hE]
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly F 1).symm
