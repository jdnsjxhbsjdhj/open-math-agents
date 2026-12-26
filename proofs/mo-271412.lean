import OMAStatements.S_mo_271412
import Mathlib

-- Problem: mo-271412
-- Upstream: https://mathoverflow.net/questions/271412
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_271412

theorem OMA.solution : type_of% @OMA.S_mo_271412.main := by
  have minimum (Q : QuotientStackData) (d : Int)
      (hd : d = stackDim Q + Q.dimStab) : IsMinTrdeg Q d := by
    unfold stackDim at hd
    have := Q.orbit_stab
    rw [show d = Q.dimX - Q.dimOrbit by omega]
    exact ⟨Q.trdeg_ge_moduli, Q.splitRep, Q.splitRep_trdeg⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q
    have hm := minimum Q _ rfl
    have unique (d : Int) (h : IsMinTrdeg Q d) : d = stackDim Q + Q.dimStab := by
      obtain ⟨x, hx⟩ := h.2
      obtain ⟨y, hy⟩ := hm.2
      have := h.1 y
      have := hm.1 x
      omega
    refine ⟨hm, unique, ?_, ?_⟩
    · intro d hd
      have := unique d hd
      omega
    · intro hz
      exact minimum Q _ (by omega)
  · intro Q1 Q2
    refine ⟨?_, minimum _ _ ?_⟩ <;> dsimp only [stackDim, prodStack] <;> omega
  · intro Q z hz
    refine ⟨?_, minimum _ _ ?_⟩ <;> dsimp only [stackDim, rigidifyStack] <;> omega
  · intro g r dimGL hg hr hGL
    refine ⟨?_, minimum _ _ ?_, ?_, rfl, minimum _ _ ?_⟩ <;>
      dsimp only [stackDim, rigidifyStack, bunStackData] <;> omega
  · intro n hn
    refine ⟨rfl, minimum _ _ ?_, minimum _ _ ?_⟩ <;>
      dsimp only [stackDim, trivialGmAction, freeGmAction] <;> omega
