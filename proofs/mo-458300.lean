import OMAStatements.S_mo_458300
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458300.main := by
  intro A _ V G H T _ _ _ _ _ _ κ ι Gv Hv Tv _ _ _ _ _ _ κv ιv locG locH locT hκ hι hex hexv hG hT Sel Sha
  have key : Sel = Sha.comap ι := by
    ext h
    simp only [Sel, Sha, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker]
    refine forall_congr' fun v => ?_
    have h1 : locT v (ι h) = ιv v (locH v h) := LinearMap.congr_fun (hT v) h
    rw [h1]
    exact (hexv v (locH v h)).symm
  have mem : ∀ h, h ∈ Sel ↔ ι h ∈ Sha := fun h => by
    rw [key]
    exact Submodule.mem_comap
  refine ⟨key, fun g => ?_, fun s hs => (mem s).1 hs, fun t ht => ?_, fun s _ => hex s⟩
  · rw [mem, (hex (κ g)).2 ⟨g, rfl⟩]
    exact Sha.zero_mem
  · obtain ⟨s, rfl⟩ := hι t
    exact ⟨s, (mem s).2 ht, rfl⟩
