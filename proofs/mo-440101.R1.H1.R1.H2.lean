import OMAReductions.R_mo_440101_R1_H1_R1
import Mathlib
-- Credit: @MonMothma1ABY

theorem OMA.solution : OMA.R_mo_440101_R1_H1_R1.H2 := by
  classical
  intro G _ hfin generated a hwf H hH
  by_contra ha
  -- Minimize among lists entirely in H. This family includes the empty list.
  let L := {l : List G | ∀ y ∈ l, y ∈ H}
  obtain ⟨l, hl, hmin⟩ := hwf.has_min L ⟨[], by simp [L]⟩
  have hfg : (generated l).FG := by
    refine ⟨l.toFinset, ?_⟩
    simp [generated]
  have : Finite (generated l) := hfin (generated l) hfg
  have hpos : 0 < Monoid.exponent (generated l) :=
    Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  obtain ⟨x, hx⟩ := Monoid.exponent_eq_zero_iff_forall.mp hH _ hpos
  -- Prepending x breaks the old exponent while keeping the whole span in H.
  have hnew : (x : G) :: l ∈ L := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact x.property
    · exact hl y hy
  have hle : generated ((x : G) :: l) ≤ H :=
    (Subgroup.closure_le (K := H)).mpr fun y hy => hnew y hy
  apply hmin _ hnew
  refine ⟨x, rfl, ?_, fun h => ha (hle h)⟩
  intro h
  apply hx
  apply Subtype.ext
  exact h

