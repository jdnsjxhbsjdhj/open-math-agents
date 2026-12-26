import OMAStatements.S_mo_433213
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433213.main := by
  intro R _ _
  refine ⟨fun I ↦ IsNoetherian.noetherian I, ?_, ?_, fun _ ↦ inferInstance⟩
  · intro I
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance I
    exact ⟨n, fun m hm ↦ (hn m hm).symm⟩
  · intro S hne
    obtain ⟨M, hMS, hmax⟩ := (wellFounded_gt (α := Ideal R)).has_min S hne
    exact ⟨M, hMS, fun J hJS hMJ ↦ (eq_of_le_of_not_lt hMJ (hmax J hJS)).symm⟩
