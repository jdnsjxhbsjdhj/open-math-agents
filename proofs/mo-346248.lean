import OMAStatements.S_mo_346248

theorem OMA.solution : type_of% @OMA.S_mo_346248.main := by
  rintro K V W _ _ _ _ _ a b c d mul hc hd ⟨u, hu⟩ h ⟨z, hz, hz'⟩
  have prop (x : V) : b x = a x * b u := by
    by_contra hn
    have ne := sub_ne_zero.mpr hn
    apply h
    refine ⟨(b x - a x * b u)⁻¹ • (x - a x • u), ?_, ?_⟩
    · simp [hu]
    · simp [smul_eq_mul, ne]
  let L := d - (b u)^2 • c
  have hs : Submodule.span K {w | ∃ x y, mul x y = w} ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro w ⟨x, y, rfl⟩
    change L (mul x y) = 0
    simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hc, hd, prop x, prop y]
    ring
  refine ⟨z, fun hm => ?_⟩
  have he := LinearMap.mem_ker.mp (hs hm)
  simp [L, hz, hz'] at he
