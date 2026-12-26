import OMAStatements.S_mo_366654
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366654.main := by
  intro G K ι _ _ V _ _ ρ π
  have hk : ∀ g : G, g ∈ π.ker ↔ ∀ i, ρ i g = 1 := fun g =>
    ⟨fun hg i => congrFun (MonoidHom.mem_ker.mp hg) i,
     fun h => MonoidHom.mem_ker.mpr (funext h)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext g
    rw [hk, Subgroup.mem_iInf]
    exact Iff.rfl
  · intro i
    refine ⟨QuotientGroup.lift π.ker (ρ i) (fun g hg => (hk g).mp hg i), ?_, ?_⟩
    · refine MonoidHom.ext fun g => ?_
      rfl
    · intro f hf
      refine MonoidHom.ext fun q => ?_
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact DFunLike.congr_fun hf g
  · intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact (QuotientGroup.eq_one_iff g).mpr ((hk g).mpr fun i => hq i)
  · rintro i W hW f ⟨g, rfl⟩ w hw
    exact hW g w hw
