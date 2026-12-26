import OMAStatements.S_mo_94425

/- Monodromy model for marked geometric structures. Between transitive G-sets a pointed equivariant forgetful map exists uniquely exactly for stabilizer inclusion. This applies to finite fibers but does not characterize which decorations are intrinsic to a surface. -/
open OMA.S_mo_94425

theorem OMA.solution : type_of% @OMA.S_mo_94425.main := by
  intro G X Y _ _ _ x y trans
  constructor
  · intro inc
    choose r hr using trans
    have well : ∀ (a b : G), a • x = b • x → a • y = b • y := by
      intro a b eq
      have h := inc (b⁻¹ * a) (by rw [mul_smul, eq, inv_smul_smul])
      rw [mul_smul] at h
      calc
        a • y = b • (b⁻¹ • (a • y)) := (smul_inv_smul _ _).symm
        _ = b • y := by rw [h]
    refine ⟨fun z => r z • y, ⟨?_, ?_⟩, ?_⟩
    · exact (well (r x) 1 ((hr x).trans (one_smul G x).symm)).trans (one_smul G y)
    · intro g z
      change r (g • z) • y = g • r z • y
      rw [← mul_smul]
      apply well
      rw [hr, mul_smul, hr]
    · rintro f ⟨hf,he⟩
      funext z
      exact (congrArg f (hr z).symm).trans ((he _ _).trans (by rw [hf]))
  · rintro ⟨f,⟨hf,he⟩,_⟩ g hg
    rw [← hf, ← he, hg]
