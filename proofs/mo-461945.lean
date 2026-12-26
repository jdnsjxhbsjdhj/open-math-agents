import OMAStatements.S_mo_461945

open OMA.S_mo_461945


theorem OMA.solution : type_of% @OMA.S_mo_461945.main := by
  intro G X A _ _ _ x trans a
  constructor
  · intro fixed
    choose t ht using trans
    let s : X → A := fun y => t y • a
    have value (g : G) : s (g • x) = g • a := by
      have h := fixed (g⁻¹ * t (g • x)) (by rw [mul_smul, ht, inv_smul_smul])
      rw [mul_smul] at h
      exact (inv_smul_eq_iff.mp h)
    refine ⟨s, ⟨fixed (t x) (ht x), ?_⟩, ?_⟩
    · intro g y
      conv => lhs; rw [← ht y, ← mul_smul, value, mul_smul]
    · rintro f ⟨base, equiv⟩
      funext y
      exact (congrArg f (ht y)).symm.trans ((equiv (t y) x).trans (congrArg (fun z => t y • z) base))
  · rintro ⟨s, ⟨base, equiv⟩, _⟩ g hg
    rw [← base, ← equiv, hg]
