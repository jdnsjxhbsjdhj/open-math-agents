import OMAStatements.S_mo_463671
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_463671.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k H D _ _ _ _ _ j r hret
    have hj : ∀ h, r (j h) = h := fun h => LinearMap.congr_fun hret h
    refine ⟨fun h => ?_, fun a => ?_, fun x => ?_⟩
    · refine Prod.ext (hj h) (Subtype.ext ?_)
      change j h - j (r (j h)) = 0
      rw [hj, sub_self]
    · have ha : r a.1 = 0 := LinearMap.mem_ker.mp a.2
      refine Prod.ext ha (Subtype.ext ?_)
      change a.1 - j (r a.1) = a.1
      rw [ha, map_zero, sub_zero]
    · refine ⟨r x, ⟨x - j (r x), ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker, map_sub, hj, sub_self]
      · change x = j (r x) + (x - j (r x))
        abel
  · intro k H D _ _ _ _ _ r hs
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
    exact Subsingleton.elim _ _
  · intro k M _ _ _ Z B T hB hT
    constructor
    · intro h
      refine le_antisymm (sup_le hB hT) fun a ha => ?_
      obtain ⟨b, hb, c, hc, e⟩ := h a ha
      exact Submodule.mem_sup.mpr ⟨b, hb, c, hc, e.symm⟩
    · intro h a ha
      rw [← h] at ha
      obtain ⟨b, hb, c, hc, e⟩ := Submodule.mem_sup.mp ha
      exact ⟨b, hb, c, hc, e.symm⟩
  · refine ⟨⊤, ⊥, ⊥, bot_le, bot_le, fun h => ?_⟩
    obtain ⟨b, hb, c, hc, e⟩ := h 1 Submodule.mem_top
    rw [Submodule.mem_bot] at hb hc
    rw [hb, hc, add_zero] at e
    exact one_ne_zero e
