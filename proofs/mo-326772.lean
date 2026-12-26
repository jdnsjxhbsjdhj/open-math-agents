import OMAStatements.S_mo_326772
import Mathlib

open OMA.S_mo_326772

theorem OMA.solution : type_of% @OMA.S_mo_326772.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Cl _ deg V h0 f hdeg hV hmono hh0
    classical
    have hex_n : ∃ n : ℕ, ∃ D ∈ V, h0 D = n := by
      obtain ⟨D, hD⟩ := hV
      exact ⟨h0 D, D, hD, rfl⟩
    let m : ℕ := Nat.find hex_n
    obtain ⟨D0, hD0V, hD0m⟩ := Nat.find_spec hex_n
    refine ⟨D0, hD0V, fun D hD => ?_, fun D1 hD1 D2 hD2 h1 h2 => ?_⟩
    · rw [hD0m]
      exact Nat.find_min' hex_n ⟨D, hD, rfl⟩
    · have hf_eq : f (deg D1) = f (deg D2) := by
        rw [← hh0 D1 hD1, ← hh0 D2 hD2, h1, h2]
      have hd_eq : deg D1 = deg D2 :=
        hmono.injOn ⟨D1, hD1, rfl⟩ ⟨D2, hD2, rfl⟩ hf_eq
      exact hdeg hd_eq
  · intro Cl _ _ D1 D2
    exact Subsingleton.elim D1 D2
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rintro ⟨a, b⟩ ha hb
    unfold h0P1P1
    constructor
    · nlinarith
    · constructor
      · intro h
        have ha1 : a = 1 := by nlinarith
        have hb1 : b = 1 := by nlinarith
        exact Prod.ext ha1 hb1
      · intro h
        rw [show a = 1 from congrArg Prod.fst h, show b = 1 from congrArg Prod.snd h]
        norm_num
