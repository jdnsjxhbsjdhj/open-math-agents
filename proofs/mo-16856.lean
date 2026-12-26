import OMAStatements.S_mo_16856

namespace OMA.Helpers

open OMA.S_mo_16856

noncomputable def reg16856_d : Data 4 := (fun t => (t.val : ℝ), fun t => (t.val : ℝ))

theorem reg16856_fits (a c : ℕ) (h1 : a + 3 ≤ c) (h2 : c ≤ 4) : Fits reg16856_d (a, c) :=
  ⟨h1, h2, 1, 0, fun t _ _ => by simp [reg16856_d]⟩

theorem reg16856_evidence (I : Interval) (e : Data 4) :
    evidence (PMF.pure (reg16856_d, I)) e = if e = reg16856_d then 1 else 0 := by
  unfold evidence
  by_cases he : e = reg16856_d
  · subst he
    rw [tsum_eq_single I]
    · simp [PMF.pure_apply]
    · intro K hK; simp [PMF.pure_apply, hK]
  · simp [PMF.pure_apply, he]

theorem reg16856_post (I K : Interval) (hK : K ≠ I) :
    posterior (PMF.pure (reg16856_d, I)) reg16856_d K <
      posterior (PMF.pure (reg16856_d, I)) reg16856_d I := by
  unfold posterior
  rw [reg16856_evidence]
  simp [PMF.pure_apply, hK]

theorem reg16856_supp (I : Interval) (hI : Fits reg16856_d I) (e : Data 4) (K : Interval)
    (h : PMF.pure (reg16856_d, I) (e, K) ≠ 0) : Fits e K := by
  simp [PMF.pure_apply] at h
  rwa [h.1, h.2]

end OMA.Helpers

open OMA.S_mo_16856 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_16856.main := by
  have hI := reg16856_fits 0 3 (by simp) (by simp)
  have hJ := reg16856_fits 1 4 (by simp) (by simp)
  refine ⟨4, reg16856_d, (0, 3), (1, 4), PMF.pure (reg16856_d, (0, 3)),
    PMF.pure (reg16856_d, (1, 4)), ?_, by decide, hI, hJ,
    reg16856_supp _ hI, reg16856_supp _ hJ, ?_, ?_,
    fun K hK => reg16856_post _ K hK, fun K hK => reg16856_post _ K hK⟩
  · intro a b h
    simpa [reg16856_d, Fin.ext_iff] using h
  · intro e
    rw [reg16856_evidence, reg16856_evidence]
  · rw [reg16856_evidence]; simp
