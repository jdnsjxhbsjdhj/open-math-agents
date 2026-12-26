import OMAStatements.S_mo_81837


open OMA.S_mo_81837 in
theorem OMA.solution : type_of% @OMA.S_mo_81837.main := by
  have h1 : ∀ N M : ℕ, N ∣ M → gamma0 M ≤ gamma0 N := fun N M h g hg => (Int.natCast_dvd_natCast.2 h).trans hg
  refine ⟨h1, fun p N M h => h1 _ _ (pow_dvd_pow p h), fun V _ _ N M h v hv g hg => hv g (h1 N M h hg), fun N hN => ?_⟩
  have : NeZero N := ⟨by omega⟩
  exact ⟨inferInstance, fun g hg => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa using congr(($(MonoidHom.mem_ker.1 hg)).1 1 0)), inferInstance⟩
