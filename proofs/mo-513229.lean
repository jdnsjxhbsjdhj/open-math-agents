import OMAStatements.S_mo_513229

open OMA.S_mo_513229

theorem OMA.solution : type_of% @OMA.S_mo_513229.main := by
  intro n m g hg
  have hg1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × ℝ => g p.1) := hg.comp contDiff_fst
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun c p => (g p.1, c * p.2), ?_, ?_⟩
    · intro c hc
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · exact (hg1.prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
      · intro p hp
        exact mul_nonneg hc.le hp
      · intro x
        simp
      · intro x
        simp
    · intro a _ b _ hab
      have h1 : ((0 : Fin n → ℝ), (1 : ℝ)) ∈ Half n := by
        show (0 : ℝ) ≤ 1
        norm_num
      have := congrFun hab ⟨_, h1⟩
      simpa [Set.restrict] using congrArg Prod.snd this
  · exact ⟨fun p => g p.1, hg1.contDiffOn, fun _ => rfl⟩
  · intro k f f' hf hf'
    have bd : ∀ x, f (x, 0) = ((f (x, 0)).1, 0) := fun x => Prod.ext rfl (hf.2.2 x)
    refine ⟨⟨hf'.1.comp hf.1 hf.2.1, hf'.2.1.comp hf.2.1, ?_⟩, ?_⟩
    · intro x
      show (f' (f (x, 0))).2 = 0
      rw [bd x]
      exact hf'.2.2 _
    · intro x
      show (f' (f (x, 0))).1 = _
      rw [← bd x]
