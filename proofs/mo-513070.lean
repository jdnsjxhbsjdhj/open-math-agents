import OMAStatements.S_mo_513070
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_513070.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L₁ L₂ _ _ e a b c
    simp [e.le_iff_le]
  · intro L₁ L₂ _ _ e a b c
    simp [e.lt_iff_lt]
  · intro L₁ L₂ _ _ e P hsup
    let S : Set L₁ := { x | P x }
    refine ⟨sSup S, hsup S (fun _ hx => hx), fun x hx => le_sSup hx, ?_, ?_⟩
    · simpa [e.symm_apply_apply] using hsup S (fun _ hx => hx)
    · intro y hy
      have hle : e.symm y ≤ sSup S := le_sSup hy
      simpa [e.apply_symm_apply] using e.monotone hle
