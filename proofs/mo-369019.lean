import OMAStatements.S_mo_369019
open OMA.S_mo_369019
-- Swapping the first two simple roots of A₃ and fixing the third would turn the pairing 0 of roots 1, 3 into the pairing -1 of roots 2, 3.
theorem OMA.solution : type_of% @OMA.S_mo_369019.main := fun ⟨f, h⟩ ↦ by
  have := f.5 (root (simple 0)) (coroot (simple 2))
  simp_all [starOrbit, f.6, f.7, f.8]
  cases this
