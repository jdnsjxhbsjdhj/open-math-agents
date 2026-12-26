import OMAReductions.R_mo_163306_R1


private lemma c4_not_iso_klein :
    ¬ Nonempty (Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  rintro ⟨e⟩
  have hklein : ∀ y : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), y * y = 1 := by
    decide
  let x : Multiplicative (ZMod 4) := Multiplicative.ofAdd (1 : ZMod 4)
  have hx2 : x * x ≠ 1 := by decide
  have hex : e (x * x) = e 1 := by
    rw [map_mul, map_one]
    exact hklein (e x)
  exact hx2 (e.injective hex)

theorem OMA.solution : OMA.R_mo_163306_R1.H1 := by
  refine ⟨c4_not_iso_klein, fun P _ M N _ _ ⟨eM⟩ ⟨eN⟩ hEq => ?_⟩
  subst hEq
  exact c4_not_iso_klein ⟨eM.symm.trans eN⟩
