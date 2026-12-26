import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1

-- Credit: @maymeridian

/-
Taking the value of a bounded table entry commutes with each generator.
The same equation for iterates transports both longer relations without
expanding the words. The depth function only takes values in ℕ.
-/
theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n hn ta tb td tpar ha hb hp ha2 hb3 hab7 hc10 hd0 hstep
  let a : Fin n → Fin n := fun i => ⟨ta i.val, ha i.val i.isLt⟩
  let b : Fin n → Fin n := fun i => ⟨tb i.val, hb i.val i.isLt⟩
  let parent : Fin n → Fin n := fun i => ⟨tpar i.val, hp i.val i.isLt⟩
  have lift (f : Fin n → Fin n) (g : ℕ → ℕ) (k : ℕ)
      (h : Function.Semiconj Fin.val f g) (hfix : ∀ i < n, g^[k] i = i)
      (i : Fin n) : f^[k] i = i :=
    Fin.ext ((h.iterate_right k i).trans (hfix i.val i.isLt))
  refine ⟨a, b, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => Fin.ext (ha2 i.val i.isLt)
  · exact fun i => Fin.ext (hb3 i.val i.isLt)
  · exact lift _ (fun y => ta (tb y)) 7 (fun _ => rfl) hab7
  · exact lift _ (fun y => ta (tb (tb (ta (tb y))))) 10 (fun _ => rfl) hc10
  · refine ⟨fun i => td i.val, parent, hd0, ?_⟩
    intro i hi
    obtain ⟨descend, edge⟩ := hstep i.val i.isLt hi
    exact ⟨descend, edge.imp (fun h => Fin.ext h) (fun h => Fin.ext h)⟩
