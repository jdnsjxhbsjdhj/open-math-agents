import OMAStatements.S_mo_146080

open OMA.S_mo_146080

theorem OMA.solution : type_of% @OMA.S_mo_146080.main := by
  intro G M _ p ρ inj fixed c n
  induction n with
  | zero => simp
  | succ n ih =>
    rintro ⟨x,h⟩
    have he (g : G) : ρ g x - x = p • ((p^n) • c g) := by
      rw [h, pow_succ', mul_smul]
    obtain ⟨z,hz⟩ := fixed x (fun g => ⟨_, he g⟩)
    apply ih
    refine ⟨z, fun g => inj ?_⟩
    change p • (ρ g z - z) = p • ((p^n) • c g)
    rw [← he, hz, map_nsmul, smul_sub]
