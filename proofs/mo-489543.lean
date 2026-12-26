import OMAStatements.S_mo_489543

theorem OMA.solution : type_of% @OMA.S_mo_489543.main := by
  refine ⟨fun P B _ _ πs ss hs => ?_, fun _ _ _ _ c hc => ⟨QuotientAddGroup.quotientKerEquivOfSurjective c hc⟩,
    fun A _ f hd => ?_, fun K V _ _ _ _ => ⟨⟨Module.evalEquiv K V⟩, by simp⟩⟩
  · let r := (AddMonoidHom.id P - πs.comp ss).codRestrict ss.ker fun x => by simp [hs]
    have hk : r.ker = πs.range := by
      ext x
      simp [r, sub_eq_zero]
      exact ⟨fun h => ⟨_, h.symm⟩, by rintro ⟨y, rfl⟩; simp [hs]⟩
    exact ⟨⟨⟨⟨fun x => (r x, ss x), fun x => x.1 + πs x.2, fun x => by simp [r],
      by rintro ⟨⟨x, hx : ss x = 0⟩, b⟩; ext <;> simp [r, hs, hx]⟩, by simp⟩⟩,
      hk ▸ ⟨QuotientAddGroup.quotientKerEquivOfRightInverse r (↑)
        (by rintro ⟨x, hx : ss x = 0⟩; ext; simp [r, hx])⟩⟩
  · ext x
    obtain ⟨b, hb⟩ := hd x ((f x).natAbs + 1) (by omega)
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ⟨_, (hb ▸ map_nsmul f _ b).trans (nsmul_eq_mul _ _)⟩ (by omega)
