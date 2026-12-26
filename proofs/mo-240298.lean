import OMAStatements.S_mo_240298
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_240298.main := by
  intro mPos mNeg k q h
  refine ⟨fun h1 => ?_, fun hk hp => ?_, ?_, ?_, ?_⟩
  · have hk : k = 0 := by omega
    have hn : mNeg = 1 := by omega
    exact ⟨hk, hn, by rw [hn]; norm_num⟩
  · have he : Even mNeg := (neg_one_pow_eq_one_iff_even (by norm_num)).mp hp
    obtain ⟨r, hr⟩ := he
    refine ⟨⟨11 - r, by omega⟩, by omega⟩
  · ring
  · ring
  · ring
