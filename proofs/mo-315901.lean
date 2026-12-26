import OMAStatements.S_mo_315901
import Mathlib

open OMA.S_mo_315901

theorem OMA.solution : type_of% @OMA.S_mo_315901.main := by
  constructor
  · intro R _ _ E M _ _ _ _
    constructor
    · intro r q hr hrq
      obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hmem : r • e ∈ torsionSub R E := (Submodule.Quotient.mk_eq_zero _).mp hrq
      obtain ⟨s, hs, hsre⟩ := hmem
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨s * r, mul_ne_zero hs hr, ?_⟩
      rwa [mul_smul]
    · intro hM f
      have hle : torsionSub R E ≤ LinearMap.ker f := by
        rintro e ⟨r, hr, hre⟩
        exact hM r (f e) hr (by rw [← map_smul, hre, map_zero])
      refine ⟨hle, Submodule.liftQ (torsionSub R E) f hle, ?_, ?_⟩
      · ext e; rfl
      · intro g hg
        apply LinearMap.ext
        intro q
        obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact congrArg (fun φ => φ e) hg
  · intro b l
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
