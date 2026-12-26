import OMAStatements.S_mo_433775
import Mathlib

open OMA.S_mo_433775

theorem OMA.solution : type_of% @OMA.S_mo_433775.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L C m hm
    letI := C.instAG
    haveI : Subsingleton (C.obj m) := C.vanish m hm
    have hker : Subsingleton (C.d m).ker :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    exact ⟨hker, fun q => @Subsingleton.elim _ hker q 0⟩
  · intro A _ X _ hIrr U V hU hV hUn hVn
    simpa using hIrr.isPreirreducible_univ U V hU hV
      (by simpa using hUn) (by simpa using hVn)
  · intro A _ F map hcomp hid X hbij a₁ a₂
    funext y
    obtain ⟨x, rfl⟩ := hbij.2 y
    have h1 : map (fun t : X => (t, a₁)) (map Prod.fst x) = x := by
      rw [← hcomp]; exact hid x
    have h2 : map (fun t : X => (t, a₂)) (map Prod.fst x) = x := by
      rw [← hcomp]; exact hid x
    exact h1.trans h2.symm
  · intro n m
    exact ⟨by omega, by omega⟩
  · intro n dX m hm; omega
