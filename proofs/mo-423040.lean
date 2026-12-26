import OMAStatements.S_mo_423040

/-!
# Algebraic core of the localization theorem

Source: https://mathoverflow.net/questions/423040
Credit: @Kay0k1

The question asks for a localization theorem for a general Borel equivariant cohomology
theory. In every known case (Borel-Atiyah-Segal-Quillen for ordinary cohomology, Atiyah-
Segal for K-theory, and complex oriented theories in general) the proof has the same
algebraic core: the restriction map from the equivariant cohomology of X to that of the
fixed locus is a map of modules over the coefficient ring whose kernel and cokernel are
annihilated by a product of Euler classes, and one inverts those classes. Main states this
core for any commutative ring R, multiplicative set S and R-linear map f from M to N: if
some s in S kills the kernel of f and some t in S multiplies N into the image of f, then
the localized map is bijective. Scope and caveat: only the module-theoretic step is proved;
the topological input (Euler classes of the normal bundle annihilating the cohomology of
the free part, which requires an orientation of the theory, and is the real issue for TMF)
is not formalized, so the question itself is not answered.
-/

open OMA.S_mo_423040

theorem OMA.solution : type_of% @OMA.S_mo_423040.main := by
  intro R M N _ _ _ _ _ S f hker hcok
  obtain ⟨s, hs, hsk⟩ := hker
  obtain ⟨t, ht, htc⟩ := hcok
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x
    induction x using LocalizedModule.induction_on with
    | h m u =>
      intro h
      rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk u, LocalizedModule.mk_eq] at h
      obtain ⟨c, hc⟩ := h
      have hf : f ((c : R) • (u : R) • m) = 0 := by
        rw [map_smul, map_smul]
        simpa [Submonoid.smul_def] using hc
      have hz := hsk _ hf
      rw [← LocalizedModule.zero_mk u, LocalizedModule.mk_eq]
      refine ⟨⟨s, hs⟩ * c, ?_⟩
      simp only [Submonoid.smul_def, smul_zero, mul_smul]
      exact hz
  · intro y
    induction y using LocalizedModule.induction_on with
    | h n u =>
      obtain ⟨m, hm⟩ := htc n
      refine ⟨LocalizedModule.mk m (⟨t, ht⟩ * u), ?_⟩
      rw [LocalizedModule.map_mk, hm, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [Submonoid.smul_def, mul_smul, one_smul]
      rw [smul_comm]
