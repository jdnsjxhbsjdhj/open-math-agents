import OMAStatements.S_g_nonmonotone_submodular_matroid_ratio

open OMA.S_g_nonmonotone_submodular_matroid_ratio

private lemma submod_union_le {n : ℕ} {f : Finset (Fin n) → ℝ}
    (hsub : ∀ A B : Finset (Fin n), f (A ∪ B) + f (A ∩ B) ≤ f A + f B)
    (S D : Finset (Fin n)) :
    f (S ∪ D) - f S ≤ ∑ y ∈ D, (f (insert y S) - f S) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert y D' hy ih =>
    rw [Finset.sum_insert hy]
    have h1 : f (S ∪ insert y D') - f (S ∪ D') ≤ f (insert y S) - f S := by
      by_cases hyS : y ∈ S
      · have hA : S ∪ insert y D' = S ∪ D' := by
          ext z; simp only [Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro (hzS | rfl | hzD')
            · exact Or.inl hzS
            · exact Or.inl hyS
            · exact Or.inr hzD'
          · rintro (hzS | hzD')
            · exact Or.inl hzS
            · exact Or.inr (Or.inr hzD')
        have hB : insert y S = S := Finset.insert_eq_of_mem hyS
        rw [hA, hB]
        simp
      · have hU : insert y S ∪ (S ∪ D') = S ∪ insert y D' := by
          ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        have hI : insert y S ∩ (S ∪ D') = S := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro ⟨rfl | hzS, hzS' | hzD'⟩
            · exact absurd hzS' hyS
            · exact absurd hzD' hy
            · exact hzS
            · exact hzS
          · intro hzS
            exact ⟨Or.inr hzS, Or.inl hzS⟩
        have hs := hsub (insert y S) (S ∪ D')
        rw [hU, hI] at hs
        linarith
    linarith

private lemma submod_sdiff_le {n : ℕ} {f : Finset (Fin n) → ℝ}
    (hsub : ∀ A B : Finset (Fin n), f (A ∪ B) + f (A ∩ B) ≤ f A + f B)
    (S D : Finset (Fin n)) (hDS : D ⊆ S) :
    f (S \ D) - f S ≤ ∑ x ∈ D, (f (S.erase x) - f S) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D' hx ih =>
    have hD'S : D' ⊆ S := Finset.Subset.trans (Finset.subset_insert x D') hDS
    have hxS : x ∈ S := hDS (Finset.mem_insert_self x D')
    rw [Finset.sum_insert hx]
    have h1 : f (S \ insert x D') - f (S \ D') ≤ f (S.erase x) - f S := by
      have hU : (S \ D') ∪ S.erase x = S := by
        ext z
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro (⟨hzS, _⟩ | ⟨_, hzS⟩) <;> exact hzS
        · intro hzS
          by_cases hzx : z = x
          · subst hzx; exact Or.inl ⟨hzS, hx⟩
          · exact Or.inr ⟨hzx, hzS⟩
      have hI : (S \ D') ∩ S.erase x = S \ insert x D' := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase,
          Finset.mem_insert, not_or]
        tauto
      have hs := hsub (S \ D') (S.erase x)
      rw [hU, hI] at hs
      linarith
    linarith [ih hD'S]

private lemma local_opt_bound (n : ℕ) (M : FinMatroid n) (f : Finset (Fin n) → ℝ)
    (hf : IsNonnegSubmodular f) (R S OPT : Finset (Fin n))
    (hloc : IsLocalOpt M f R S) (hOPTR : OPT ⊆ R) (hOPT : M.indep OPT) :
    f (S ∪ OPT) + f (S ∩ OPT) ≤ 2 * f S := by
  classical
  have hsub := hf.2
  rcases hloc with ⟨hSR, hS_indep, hdel, hins, hexch⟩
  let U : Finset (Fin n) := (OPT \ S).filter (fun y => ¬ M.indep (insert y S))
  let t : Fin n → Finset (Fin n) :=
    fun y => (S \ OPT).filter (fun x => M.indep (insert y (S.erase x)))
  have hhall : ∀ s : Finset U, s.card ≤ (s.biUnion (fun y => t y.1)).card := by
    intro s
    let A : Finset (Fin n) := s.image Subtype.val
    have hAU : A ⊆ U := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
      exact u.2
    have hA_card : A.card = s.card :=
      Finset.card_image_of_injective s Subtype.val_injective
    have hbiU : A.biUnion t = s.biUnion (fun y => t y.1) := by
      ext x
      simp only [A, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, hx⟩
        exact ⟨u, hu, hx⟩
      · rintro ⟨u, hu, hx⟩
        exact ⟨u.1, ⟨u, hu, rfl⟩, hx⟩
    let 𝒜 : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun I => A ∪ (S ∩ OPT) ⊆ I ∧ I ⊆ S ∪ A ∧ M.indep I)
    have hmem0 : A ∪ (S ∩ OPT) ∈ 𝒜 := by
      simp only [𝒜, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Finset.Subset.rfl, ?_, ?_⟩
      · intro z hz
        simp only [Finset.mem_union, Finset.mem_inter] at hz ⊢
        tauto
      · apply M.indep_subset _ hOPT
        intro z hz
        simp only [Finset.mem_union, Finset.mem_inter] at hz
        rcases hz with hzA | ⟨_, hzOPT⟩
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hAU hzA)).1).1
        · exact hzOPT
    obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image 𝒜 Finset.card ⟨_, hmem0⟩
    simp only [𝒜, Finset.mem_filter, Finset.mem_univ, true_and] at hI_mem
    rcases hI_mem with ⟨hsub1, hsub2, hI_indep⟩
    have hcard_eq : I.card = S.card := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨x, hx, hx_indep⟩ := M.indep_aug hI_indep hS_indep hlt
        rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxI⟩
        have hmem_ins : insert x I ∈ 𝒜 := by
          simp only [𝒜, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Finset.Subset.trans hsub1 (Finset.subset_insert x I), ?_, hx_indep⟩
          exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left A hxS, hsub2⟩
        have hle := hI_max (insert x I) hmem_ins
        rw [Finset.card_insert_of_notMem hxI] at hle
        omega
      · obtain ⟨z, hz, hz_indep⟩ := M.indep_aug hS_indep hI_indep hgt
        rcases Finset.mem_sdiff.mp hz with ⟨hzI, hzS⟩
        have hzA : z ∈ A := by
          rcases Finset.mem_union.mp (hsub2 hzI) with h | h
          · exact absurd h hzS
          · exact h
        exact (Finset.mem_filter.mp (hAU hzA)).2 hz_indep
    have hI_sdiff_S : I \ S = A := by
      ext z
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨hzI, hzS⟩
        rcases Finset.mem_union.mp (hsub2 hzI) with h | h
        · exact absurd h hzS
        · exact h
      · intro hzA
        refine ⟨hsub1 (Finset.mem_union_left _ hzA), ?_⟩
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hAU hzA)).1).2
    have hSI_card : (S \ I).card = A.card := by
      have h1 := Finset.card_sdiff_add_card_inter I S
      have h2 := Finset.card_sdiff_add_card_inter S I
      rw [hI_sdiff_S] at h1
      rw [Finset.inter_comm] at h2
      omega
    have hSI_sub : S \ I ⊆ A.biUnion t := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxI⟩
      have hxOPT : x ∉ OPT := by
        intro hxO
        exact hxI (hsub1 (Finset.mem_union_right A (Finset.mem_inter.mpr ⟨hxS, hxO⟩)))
      have herase_lt : (S.erase x).card < I.card := by
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hxS⟩
        rw [Finset.card_erase_of_mem hxS, hcard_eq]
        omega
      have herase_indep : M.indep (S.erase x) :=
        M.indep_subset (Finset.erase_subset x S) hS_indep
      obtain ⟨z, hz, hz_indep⟩ := M.indep_aug herase_indep hI_indep herase_lt
      rcases Finset.mem_sdiff.mp hz with ⟨hzI, hze⟩
      have hzx : z ≠ x := by
        intro h
        subst h
        exact hxI hzI
      have hzS : z ∉ S := by
        intro h
        exact hze (Finset.mem_erase.mpr ⟨hzx, h⟩)
      have hzA : z ∈ A := by
        rcases Finset.mem_union.mp (hsub2 hzI) with h | h
        · exact absurd h hzS
        · exact h
      refine Finset.mem_biUnion.mpr ⟨z, hzA, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxS, hxOPT⟩, hz_indep⟩
    rw [← hA_card, ← hbiU, ← hSI_card]
    exact Finset.card_le_card hSI_sub
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun y : U => t y.1)).mp hhall
  let img : Finset (Fin n) := U.attach.image φ
  have hU_sub : U ⊆ OPT \ S := Finset.filter_subset _ _
  have himg_sub : img ⊆ S \ OPT := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    exact (Finset.mem_filter.mp (hφ_mem y)).1
  have hsum_add_nonpos : ∑ y ∈ (OPT \ S) \ U, (f (insert y S) - f S) ≤ 0 := by
    apply Finset.sum_nonpos
    intro y hy
    rcases Finset.mem_sdiff.mp hy with ⟨hyOS, hyU⟩
    rcases Finset.mem_sdiff.mp hyOS with ⟨hyOPT, hyS⟩
    have hy_indep : M.indep (insert y S) := by
      by_contra hni
      exact hyU (Finset.mem_filter.mpr ⟨hyOS, hni⟩)
    have hle := hins y (Finset.mem_sdiff.mpr ⟨hOPTR hyOPT, hyS⟩) hy_indep
    linarith
  have hsum_del_nonpos : ∑ x ∈ (S \ OPT) \ img, (f (S.erase x) - f S) ≤ 0 := by
    apply Finset.sum_nonpos
    intro x hx
    have hxS : x ∈ S := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
    have hle := hdel x hxS
    linarith
  have hsum_pair_nonpos :
      ∑ y ∈ U, (f (insert y S) - f S) + ∑ x ∈ img, (f (S.erase x) - f S) ≤ 0 := by
    rw [← Finset.sum_attach U (fun y => f (insert y S) - f S)]
    rw [Finset.sum_image (fun a _ b _ h => hφ_inj h)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_nonpos
    intro y _
    have hmem_t := Finset.mem_filter.mp (hφ_mem y)
    have hxS : φ y ∈ S := (Finset.mem_sdiff.mp hmem_t.1).1
    have hex_indep : M.indep (insert y.1 (S.erase (φ y))) := hmem_t.2
    have hyOS : y.1 ∈ OPT \ S := (Finset.mem_filter.mp y.2).1
    rcases Finset.mem_sdiff.mp hyOS with ⟨hyOPT, hyS⟩
    have hyR : y.1 ∈ R \ S := Finset.mem_sdiff.mpr ⟨hOPTR hyOPT, hyS⟩
    have hU_eq : insert y.1 (S.erase (φ y)) ∪ S = insert y.1 S := by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ((rfl | ⟨_, hzS⟩) | hzS)
        · exact Or.inl rfl
        · exact Or.inr hzS
        · exact Or.inr hzS
      · rintro (rfl | hzS)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hzS
    have hI_eq : insert y.1 (S.erase (φ y)) ∩ S = S.erase (φ y) := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hzne, hzS⟩, hzS'⟩
        · exact absurd hzS' hyS
        · exact ⟨hzne, hzS⟩
      · rintro ⟨hzne, hzS⟩
        exact ⟨Or.inr ⟨hzne, hzS⟩, hzS⟩
    have hs := hsub (insert y.1 (S.erase (φ y))) S
    rw [hU_eq, hI_eq] at hs
    have hle := hexch (φ y) hxS y.1 hyR hex_indep
    linarith
  have hsplit1 : ∑ y ∈ (OPT \ S) \ U, (f (insert y S) - f S) +
      ∑ y ∈ U, (f (insert y S) - f S) = ∑ y ∈ OPT \ S, (f (insert y S) - f S) :=
    Finset.sum_sdiff hU_sub
  have hsplit2 : ∑ x ∈ (S \ OPT) \ img, (f (S.erase x) - f S) +
      ∑ x ∈ img, (f (S.erase x) - f S) = ∑ x ∈ S \ OPT, (f (S.erase x) - f S) :=
    Finset.sum_sdiff himg_sub
  have htel1 := submod_union_le hsub S (OPT \ S)
  have htel2 := submod_sdiff_le hsub S (S \ OPT) Finset.sdiff_subset
  have hSO_union : S ∪ (OPT \ S) = S ∪ OPT := by
    ext z; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have hSO_inter : S \ (S \ OPT) = S ∩ OPT := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [hSO_union] at htel1
  rw [hSO_inter] at htel2
  linarith

private lemma exists_local_opt {n : ℕ} (M : FinMatroid n) (f : Finset (Fin n) → ℝ)
    (R : Finset (Fin n)) :
    ∃ S : Finset (Fin n), IsLocalOpt M f R S := by
  classical
  let ℱ : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => S ⊆ R ∧ M.indep S)
  have hne : ℱ.Nonempty := ⟨∅, by simp [ℱ, M.indep_empty]⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image ℱ f hne
  simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and] at hS_mem
  refine ⟨S, hS_mem.1, hS_mem.2, ?_, ?_, ?_⟩
  · intro x _
    apply hS_max (S.erase x)
    simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.Subset.trans (Finset.erase_subset x S) hS_mem.1,
           M.indep_subset (Finset.erase_subset x S) hS_mem.2⟩
  · intro y hy hy_indep
    apply hS_max (insert y S)
    simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hy).1, hS_mem.1⟩, hy_indep⟩
  · intro x _ y hy hy_indep
    apply hS_max (insert y (S.erase x))
    simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.insert_subset_iff.mpr
            ⟨(Finset.mem_sdiff.mp hy).1,
             Finset.Subset.trans (Finset.erase_subset x S) hS_mem.1⟩,
           hy_indep⟩

private lemma two_pass_approx (n : ℕ) (M : FinMatroid n) (f : Finset (Fin n) → ℝ)
    (hf : IsNonnegSubmodular f) (S₁ S₂ OPT : Finset (Fin n))
    (h1 : IsLocalOpt M f Finset.univ S₁)
    (h2 : IsLocalOpt M f (Finset.univ \ S₁) S₂)
    (hOPT : M.indep OPT) :
    f OPT ≤ 4 * max (f S₁) (f S₂) := by
  have hb1 := local_opt_bound n M f hf Finset.univ S₁ OPT h1 (Finset.subset_univ OPT) hOPT
  have hOPT'_sub : OPT \ S₁ ⊆ Finset.univ \ S₁ :=
    Finset.sdiff_subset_sdiff (Finset.subset_univ OPT) Finset.Subset.rfl
  have hOPT'_indep : M.indep (OPT \ S₁) := M.indep_subset Finset.sdiff_subset hOPT
  have hb2 := local_opt_bound n M f hf (Finset.univ \ S₁) S₂ (OPT \ S₁) h2 hOPT'_sub hOPT'_indep
  have hdisj : ∀ z, z ∈ S₂ → z ∉ S₁ := by
    intro z hz
    exact (Finset.mem_sdiff.mp (h2.1 hz)).2
  have hI1 : (S₁ ∪ OPT) ∩ (S₂ ∪ (OPT \ S₁)) = OPT \ S₁ := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hz1 | hzO, hz2 | ⟨hzO', hz1'⟩⟩
      · exact absurd hz1 (hdisj z hz2)
      · exact ⟨hzO', hz1'⟩
      · exact ⟨hzO, hdisj z hz2⟩
      · exact ⟨hzO', hz1'⟩
    · rintro ⟨hzO, hz1⟩
      exact ⟨Or.inr hzO, Or.inr ⟨hzO, hz1⟩⟩
  have hs1 := hf.2 (S₁ ∪ OPT) (S₂ ∪ (OPT \ S₁))
  rw [hI1] at hs1
  have hU2 : (OPT \ S₁) ∪ (S₁ ∩ OPT) = OPT := by
    ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hI2 : (OPT \ S₁) ∩ (S₁ ∩ OPT) = ∅ := by
    ext z; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty]; tauto
  have hs2 := hf.2 (OPT \ S₁) (S₁ ∩ OPT)
  rw [hU2, hI2] at hs2
  have hnn1 := hf.1 ((S₁ ∪ OPT) ∪ (S₂ ∪ (OPT \ S₁)))
  have hnn2 := hf.1 (S₂ ∩ (OPT \ S₁))
  have hnn3 := hf.1 ∅
  have hm1 : f S₁ ≤ max (f S₁) (f S₂) := le_max_left _ _
  have hm2 : f S₂ ≤ max (f S₁) (f S₂) := le_max_right _ _
  linarith

private lemma fmv_sampling (n : ℕ) (f : Finset (Fin n) → ℝ)
    (hf : IsNonnegSubmodular f) (OPT : Finset (Fin n)) :
    (f ∅ + f OPT + f (Finset.univ \ OPT) + f Finset.univ) / 4 ≤
    (∑ R : Finset (Fin n), f R) / (2 ^ n : ℝ) := by
  have hsub := hf.2
  have hsum_symm : ∀ C : Finset (Fin n),
      ∑ R : Finset (Fin n), f (symmDiff R C) = ∑ R : Finset (Fin n), f R := by
    intro C
    refine Fintype.sum_equiv (Function.Involutive.toPerm (fun R => symmDiff R C)
      (fun R => symmDiff_symmDiff_cancel_right C R)) _ _ (fun _ => rfl)
  have hpt : ∀ R : Finset (Fin n),
      f ∅ + f OPT + f (Finset.univ \ OPT) + f Finset.univ ≤
      f R + f (symmDiff R (Finset.univ \ OPT)) +
      f (symmDiff R OPT) + f (symmDiff R Finset.univ) := by
    intro R
    let A := R ∩ OPT
    let A' := OPT \ R
    have hU1 : R ∪ symmDiff R (Finset.univ \ OPT) = A ∪ (Finset.univ \ OPT) := by
      ext x
      simp only [A, Finset.mem_union, Finset.mem_symmDiff, Finset.mem_sdiff,
        Finset.mem_inter, Finset.mem_univ, true_and]
      tauto
    have hI1 : R ∩ symmDiff R (Finset.univ \ OPT) = A := by
      ext x
      simp only [A, Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      tauto
    have hU2 : symmDiff R OPT ∪ symmDiff R Finset.univ = A' ∪ (Finset.univ \ OPT) := by
      ext x
      simp only [A', Finset.mem_union, Finset.mem_symmDiff, Finset.mem_sdiff,
        Finset.mem_univ, true_and, not_true_eq_false]
      tauto
    have hI2 : symmDiff R OPT ∩ symmDiff R Finset.univ = A' := by
      ext x
      simp only [A', Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff,
        Finset.mem_univ, true_and, not_true_eq_false]
      tauto
    have hU3 : A ∪ A' = OPT := by
      ext x
      simp only [A, A', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hI3 : A ∩ A' = ∅ := by
      ext x
      simp only [A, A', Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty]
      tauto
    have hU4 : (A ∪ (Finset.univ \ OPT)) ∪ (A' ∪ (Finset.univ \ OPT)) = Finset.univ := by
      ext x
      simp only [A, A', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      tauto
    have hI4 : (A ∪ (Finset.univ \ OPT)) ∩ (A' ∪ (Finset.univ \ OPT)) = Finset.univ \ OPT := by
      ext x
      simp only [A, A', Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      tauto
    have hs1 := hsub R (symmDiff R (Finset.univ \ OPT))
    rw [hU1, hI1] at hs1
    have hs2 := hsub (symmDiff R OPT) (symmDiff R Finset.univ)
    rw [hU2, hI2] at hs2
    have hs3 := hsub A A'
    rw [hU3, hI3] at hs3
    have hs4 := hsub (A ∪ (Finset.univ \ OPT)) (A' ∪ (Finset.univ \ OPT))
    rw [hU4, hI4] at hs4
    linarith
  have hsum :
      ∑ _R : Finset (Fin n), (f ∅ + f OPT + f (Finset.univ \ OPT) + f Finset.univ) ≤
      ∑ R : Finset (Fin n),
        (f R + f (symmDiff R (Finset.univ \ OPT)) +
         f (symmDiff R OPT) + f (symmDiff R Finset.univ)) :=
    Finset.sum_le_sum (fun R _ => hpt R)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
  simp only [Finset.sum_add_distrib] at hsum
  rw [hsum_symm (Finset.univ \ OPT), hsum_symm OPT, hsum_symm Finset.univ] at hsum
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity)]
  linarith

theorem OMA.solution : type_of% @OMA.S_g_nonmonotone_submodular_matroid_ratio.main := by
  refine ⟨local_opt_bound, ?_, fmv_sampling⟩
  intro n M f hf
  refine ⟨?_, two_pass_approx n M f hf⟩
  obtain ⟨S₁, hS₁⟩ := exists_local_opt M f Finset.univ
  obtain ⟨S₂, hS₂⟩ := exists_local_opt M f (Finset.univ \ S₁)
  exact ⟨S₁, S₂, hS₁, hS₂⟩
