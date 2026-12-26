import OMAStatements.S_mo_384785

theorem OMA.solution : type_of% @OMA.S_mo_384785.main := by
  intro V W _ _ _ _ π ψ a b hp hab hq hk w
  obtain ⟨v, rfl⟩ := hp w
  have hn := sub_ne_zero.mpr hab
  have he := hk (ψ v - a • v) (by rw [map_sub, map_smul, hq, sub_self])
  rw [map_sub, map_smul, smul_sub] at he
  let x := (a-b)⁻¹ • (ψ v - b • v)
  have hx : π x = π v := by
    unfold x
    rw [map_smul, map_sub, map_smul, hq, ← sub_smul, inv_smul_smul₀ hn]
  have hy : ψ x = a • x := by
    unfold x
    rw [map_smul, map_sub, map_smul, sub_eq_iff_eq_add.mp he]
    module
  refine ⟨x, ⟨hx, hy⟩, ?_⟩
  rintro y ⟨h, k⟩
  have hd := hk (y-x) (by rw [map_sub, hx, h, sub_self])
  rw [map_sub, k, hy, ← smul_sub] at hd
  exact sub_eq_zero.mp ((smul_eq_zero.mp (show (a-b) • (y-x) = 0 by
    rw [sub_smul, hd, sub_self])).resolve_left hn)
