import OMAStatements.S_mo_191564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_191564.main := by
  intro k _ A0 B0 H1 A1 B1 _ _ _ _ _ _ _ _ _ _ f0 i p f1 h0 h1 h2
  have e0 : LinearMap.ker i = LinearMap.range f0 := LinearMap.exact_iff.mp h0
  have e1 : LinearMap.ker p = LinearMap.range i := LinearMap.exact_iff.mp h1
  have e2 : LinearMap.ker f1 = LinearMap.range p := LinearMap.exact_iff.mp h2
  refine ⟨⟨(LinearMap.range f0).liftQ i e0.ge,
    p.codRestrict (LinearMap.ker f1) (fun x => (h2 (p x)).mpr ⟨x, rfl⟩), ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ e0.le
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := (h2 y).mp hy
    exact ⟨x, Subtype.ext hx⟩
  · intro x
    rw [Submodule.range_liftQ, ← e1, LinearMap.mem_ker, Subtype.ext_iff]
    rfl
  · rw [← LinearMap.ker_eq_bot, ← LinearMap.range_eq_top, e0, ← e2,
      LinearMap.range_eq_bot, LinearMap.ker_eq_top]
  · intro _ _
    have hfin : Module.Finite k H1 := by
      refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker p ?_ ?_⟩
      · exact IsNoetherian.noetherian _
      · rw [top_inf_eq, e1, LinearMap.range_eq_map]
        exact Submodule.FG.map _ Module.Finite.fg_top
    have r0 := LinearMap.finrank_range_add_finrank_ker i
    have r1 := LinearMap.finrank_range_add_finrank_ker p
    have r2 := LinearMap.finrank_range_add_finrank_ker f1
    rw [e0] at r0
    rw [e1] at r1
    rw [e2] at r2
    refine ⟨by omega, ?_⟩
    rintro (h | h)
    · have : Module.finrank k (LinearMap.range f0) ≠ 0 := fun h' =>
        h (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h'))
      omega
    · have : Module.finrank k (LinearMap.range f1) ≠ 0 := fun h' =>
        h (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h'))
      omega
