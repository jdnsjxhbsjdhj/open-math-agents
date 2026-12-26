import OMAStatements.S_mo_279504

open OMA.S_mo_279504

namespace OMA.P279504

theorem dvd4 (K D V : Type) [Field K] [DivisionRing D] [Algebra K D] [AddCommGroup V] [Module K V]
    [Module D V] [IsScalarTower K D V] (h : Module.finrank K D = 4) :
    4 ∣ Module.finrank K V := by
  rw [← Module.finrank_mul_finrank K D V, h]
  exact Dvd.intro _ rfl

end OMA.P279504

open OMA.P279504

theorem OMA.solution : type_of% @OMA.S_mo_279504.main := by
  refine ⟨dvd4, ?_, ?_⟩
  · intro K D V _ _ _ _ _ _ _ hD hV
    have := dvd4 K D V hD
    rw [hV] at this
    omega
  · intro K L _ _ _ hL
    exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hL, inferInstance⟩
