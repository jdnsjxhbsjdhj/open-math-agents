import OMAStatements.S_mo_506588
import Mathlib

open OMA.S_mo_506588

theorem OMA.solution : type_of% @OMA.S_mo_506588.main := by
  constructor
  · intro X Y hX hY h0
    constructor
    · intro h
      exact h 1
    · intro h1 n
      match n with
      | 0 => exact h0
      | 1 => exact h1
      | n + 2 =>
        obtain ⟨eX⟩ := hX (n + 2) (by omega)
        obtain ⟨eY⟩ := hY (n + 2) (by omega)
        exact ⟨eX.trans eY.symm⟩
  · intro k hk
    let X : HomotopyProfile := ⟨fun _ => PUnit⟩
    let Y : HomotopyProfile := ⟨fun n => if n = k + 1 then Bool else PUnit⟩
    refine ⟨X, Y, ?_, ?_⟩
    · intro n
      by_cases hle : n ≤ k
      · have hne : n ≠ k + 1 := by omega
        simp [truncProfile, X, Y, hle, hne]
      · simp [truncProfile, hle]
    · refine ⟨fun e => ?_⟩
      have hY : Y.pi (k + 1) = Bool := by simp [Y]
      let e' : PUnit.{1} ≃ Bool := e.trans (Equiv.cast hY)
      have h1 : e'.symm true = e'.symm false := Subsingleton.elim _ _
      have h2 : true = false := by
        simpa using congrArg e' h1
      exact Bool.noConfusion h2
