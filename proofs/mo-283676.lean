import OMAStatements.S_mo_283676
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_283676.main := by
  constructor
  · intro G X _ _ H x
    refine ⟨?_, fun _ ↦ Iff.rfl⟩
    rintro y ⟨h, rfl⟩
    exact ⟨(h : G), rfl⟩
  · intro M H₁ H₂ _ _ _ φ hφ
    dsimp only
    refine ⟨inferInstance, inferInstance, ?_, ?_⟩
    · ext m
      simp only [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.comp_apply,
        Subgroup.mem_bot]
      constructor
      · rintro ⟨h2, h1⟩
        exact hφ (by rw [map_one]; exact Prod.ext h1 h2)
      · rintro rfl; simp
    · intro a ha b hb
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at ha hb
      change (φ a).2 = 1 at ha
      change (φ b).1 = 1 at hb
      refine hφ ?_
      rw [map_mul, map_mul]
      exact Prod.ext (by simp [hb]) (by simp [ha])
