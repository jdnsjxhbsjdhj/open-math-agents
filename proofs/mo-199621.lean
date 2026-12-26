import OMAStatements.S_mo_199621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199621.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R M N _ _ _ _ _ I φ
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  · intro R M N _ _ _ _ _ I φ hinj hpull
    have hmap : Submodule.map φ (I • ⊤) ≤ I • ⊤ := by
      rw [Submodule.map_smul'']
      exact Submodule.smul_mono le_rfl le_top
    refine ⟨{
      toFun := fun ⟨m, hm⟩ ↦ ⟨φ m, ⟨⟨m, rfl⟩, hmap ⟨m, hm, rfl⟩⟩⟩
      invFun := fun ⟨n, ⟨hr, hn⟩⟩ ↦
        ⟨(hpull n hn hr).choose, (hpull n hn hr).choose_spec.1⟩
      left_inv := fun ⟨m, hm⟩ ↦ by
        apply Subtype.ext
        exact hinj (hpull (φ m) (hmap ⟨m, hm, rfl⟩) ⟨m, rfl⟩).choose_spec.2
      right_inv := fun ⟨n, ⟨hr, hn⟩⟩ ↦ by
        apply Subtype.ext
        exact (hpull n hn hr).choose_spec.2
      map_add' := fun ⟨a, _⟩ ⟨b, _⟩ ↦ by apply Subtype.ext; exact map_add φ a b
      map_smul' := fun r ⟨a, _⟩ ↦ by apply Subtype.ext; exact map_smul φ r a }⟩
  · intro A M _ _ _ I
    exact ⟨Ideal.mk_ker, fun _ hm ↦ (Submodule.Quotient.mk_eq_zero _).mpr hm⟩
