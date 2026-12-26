import OMAStatements.S_mo_267151

-- The disproof in PR #73792 was shortened in receipt 11426.
-- This version keeps the rational indicator and its Baire category argument.
-- Perplexity Claude Opus 5.6 High drafted the shortening.
-- Perplexity GPT-6.3 Astra High revised and checked it.
-- Codex GPT-6.3 Astra independently verified this file.
open Set OMA.S_mo_267151 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267151.main) := by
  classical
  intro h
  let f (x : ℝ) : ℝ := if Irrational x then 0 else 1
  have u (x : ℝ) : f x ≤ 1 := by dsimp [f]; split_ifs <;> norm_num
  have b (x : ℝ) : |f x| ≤ 1 := by dsimp [f]; split_ifs <;> norm_num
  have fs {s : Set ℝ} (hs : IsClosed s) : IsFSigma s :=
    ⟨fun _ => s, fun _ => hs, (iUnion_const s).symm⟩
  have r : reg f = f := funext fun x => by
    let g (z : ℝ) := if z = x then f x else 1
    have hg : SB2 g := fun c => fs <| by
      by_cases k : 1 < c
      · rw [show g ⁻¹' Iio c = univ from eq_univ_of_forall fun z => by
          change g z < c
          dsimp [g]
          split_ifs
          · exact (u x).trans_lt k
          · exact k]
        exact isClosed_univ
      · refine ((finite_singleton x).subset ?_).isClosed
        intro z hz
        change z = x
        by_contra e
        exact k (by simpa [g, e] using hz)
    unfold reg
    refine IsLeast.csInf_eq ⟨⟨g, hg, ?_, by simp [g]⟩, ?_⟩
    · intro z
      by_cases e : z = x
      · simp [g, e]
      · simpa [g, e] using u z
    · rintro _ ⟨a, -, k, rfl⟩
      exact k x
  obtain ⟨F, c, e⟩ := h ℝ f ⟨1, b⟩ (1 / 2)
  have eq : (⋃ n, F n)ᶜ = {x : ℝ | ¬Irrational x} := by
    rw [← e, r]
    ext x
    by_cases i : Irrational x <;> norm_num [f, i]
  have G : IsGδ {x : ℝ | ¬ Irrational x} := by
    rw [← eq, compl_iUnion]
    exact IsGδ.iInter_of_isOpen fun n => (c n).isOpen_compl
  have D : Dense {x : ℝ | ¬ Irrational x} :=
    Rat.denseRange_cast.mono (by rintro _ ⟨q, rfl⟩; exact Rat.not_irrational q)
  obtain ⟨x, i, j⟩ := (Dense.inter_of_Gδ IsGδ.setOfPred_irrational G dense_irrational D).nonempty
  exact j i
