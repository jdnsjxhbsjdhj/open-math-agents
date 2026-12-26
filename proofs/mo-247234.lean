import OMAStatements.S_mo_247234

open OMA.S_mo_247234 CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u

section
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproductsOfShape ℕ C]

lemma compact_normal [HasZeroObject C] {U : C} (hU : IsCompactObject U) (Z : ℕ → C)
    (g : U ⟶ ∐ Z) :
    ∃ N : ℕ, (∀ j, N ≤ j → g ≫ Sigma.π Z j = 0) ∧
      ((∀ j, g ≫ Sigma.π Z j = 0) → g = 0) := by
  obtain ⟨N, h, hg⟩ := hU Z g
  have key : ∀ j, g ≫ Sigma.π Z j = if j < N then h j else 0 := by
    intro j
    rw [hg, Preadditive.sum_comp]
    by_cases hj : j < N
    · rw [if_pos hj, Finset.sum_eq_single j]
      · rw [Category.assoc, Sigma.ι_π_eq_id, Category.comp_id]
      · intro b _ hb
        rw [Category.assoc, Sigma.ι_π_of_ne _ hb, comp_zero]
      · intro hn
        exact absurd (Finset.mem_range.2 hj) hn
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbj : b ≠ j := by
        rintro rfl
        exact hj (Finset.mem_range.1 hb)
      rw [Category.assoc, Sigma.ι_π_of_ne _ hbj, comp_zero]
  refine ⟨N, fun j hj => ?_, fun h0 => ?_⟩
  · rw [key, if_neg (by omega)]
  · rw [hg]
    refine Finset.sum_eq_zero fun b hb => ?_
    have := h0 b
    rw [key, if_pos (Finset.mem_range.1 hb)] at this
    rw [this, zero_comp]

lemma shift_sum [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] {U : C}
    (hU : IsCompactObject U) (a : ℤ) (Z : ℕ → C) (g : U ⟶ (∐ Z)⟦a⟧) :
    ∃ (N : ℕ) (h : ∀ i, U ⟶ (Z i)⟦a⟧),
      g = ∑ i ∈ Finset.range N, h i ≫ (Sigma.ι Z i)⟦a⟧' := by
  obtain ⟨N, h, hg⟩ := hU (fun i => (Z i)⟦a⟧) (g ≫ inv (sigmaComparison (shiftFunctor C a) Z))
  refine ⟨N, h, ?_⟩
  have h2 : g = (g ≫ inv (sigmaComparison (shiftFunctor C a) Z)) ≫
      sigmaComparison (shiftFunctor C a) Z := by simp
  rw [h2, hg, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc, ι_comp_sigmaComparison]

lemma compact_shift [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] {U : C}
    (hU : IsCompactObject U) (k : ℤ) : IsCompactObject (U⟦k⟧) := by
  intro Z g
  let e : U ≅ (U⟦k⟧)⟦-k⟧ := (shiftShiftNeg U k).symm
  obtain ⟨N, h, hg⟩ := shift_sum hU (-k) Z (e.hom ≫ g⟦-k⟧')
  refine ⟨N, fun i => (shiftFunctor C (-k)).preimage (e.inv ≫ h i), ?_⟩
  apply (shiftFunctor C (-k)).map_injective
  rw [Functor.map_sum]
  have h2 : g⟦-k⟧' = e.inv ≫ (e.hom ≫ g⟦-k⟧') := by simp
  rw [h2, hg, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Functor.map_comp, Functor.map_preimage, Category.assoc]

variable [HasZeroObject C]

lemma oss_zero (F : ℕ ⥤ C) :
    oneSubShift F ≫ Sigma.π (fun n => F.obj n) 0 = Sigma.π (fun n => F.obj n) 0 := by
  refine Sigma.hom_ext _ _ fun b => ?_
  unfold oneSubShift
  rw [Sigma.ι_desc_assoc, Preadditive.sub_comp, Category.assoc,
    Sigma.ι_π_of_ne (fun n => F.obj n) (Nat.succ_ne_zero b), comp_zero, sub_zero]

lemma oss_succ (F : ℕ ⥤ C) (j : ℕ) :
    oneSubShift F ≫ Sigma.π (fun n => F.obj n) (j + 1) =
      Sigma.π (fun n => F.obj n) (j + 1) - Sigma.π (fun n => F.obj n) j ≫ step F j := by
  refine Sigma.hom_ext _ _ fun b => ?_
  unfold oneSubShift
  rw [Sigma.ι_desc_assoc, Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc]
  congr 1
  by_cases hb : b = j
  · subst hb
    rw [Sigma.ι_π_eq_id, Category.comp_id, ← Category.assoc, Sigma.ι_π_eq_id, Category.id_comp]
  · rw [Sigma.ι_π_of_ne (fun n => F.obj n) (fun h => hb (Nat.succ_injective h)), comp_zero,
      ← Category.assoc, Sigma.ι_π_of_ne (fun n => F.obj n) hb, zero_comp]

lemma incl_step (F : ℕ ⥤ C) {Y : C} (q : (∐ fun n => F.obj n) ⟶ Y)
    (hq : oneSubShift F ≫ q = 0) (n : ℕ) : step F n ≫ incl F q (n + 1) = incl F q n := by
  have h := congrArg (fun t => Sigma.ι (fun n => F.obj n) n ≫ t) hq
  simp only [oneSubShift, Sigma.ι_desc_assoc, Preadditive.sub_comp, comp_zero] at h
  rw [sub_eq_zero, Category.assoc] at h
  exact h.symm

lemma incl_map (F : ℕ ⥤ C) {Y : C} (q : (∐ fun n => F.obj n) ⟶ Y)
    (hq : oneSubShift F ≫ q = 0) (n m : ℕ) (h : n ≤ m) :
    F.map (homOfLE h) ≫ incl F q m = incl F q n := by
  induction m, h using Nat.le_induction with
  | base =>
    have : homOfLE (le_refl n) = 𝟙 n := Subsingleton.elim _ _
    rw [this, F.map_id, Category.id_comp]
  | succ m hm ih =>
    have : homOfLE (Nat.le_succ_of_le hm) = homOfLE hm ≫ homOfLE m.le_succ :=
      Subsingleton.elim _ _
    rw [this, F.map_comp, Category.assoc]
    exact (congrArg _ (incl_step F q hq m)).trans ih

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

lemma shift_oss_injective (F : ℕ ⥤ C) {S : C} (hS : IsCompactObject S)
    (h : S ⟶ (∐ fun n => F.obj n)⟦(1 : ℤ)⟧) (h0 : h ≫ (oneSubShift F)⟦(1 : ℤ)⟧' = 0) : h = 0 := by
  obtain ⟨N, c, hc⟩ := shift_sum hS 1 _ h
  have hz : ∀ j, h ≫ (Sigma.π (fun n => F.obj n) j)⟦(1 : ℤ)⟧' = 0 := by
    intro j
    induction j with
    | zero =>
      rw [← oss_zero, Functor.map_comp, ← Category.assoc, h0, zero_comp]
    | succ j ih =>
      have h1 : h ≫ (oneSubShift F ≫ Sigma.π (fun n => F.obj n) (j + 1))⟦(1 : ℤ)⟧' = 0 := by
        rw [Functor.map_comp, ← Category.assoc, h0, zero_comp]
      rw [oss_succ, Functor.map_sub, Preadditive.comp_sub, Functor.map_comp, ← Category.assoc,
        ih, zero_comp, sub_zero] at h1
      exact h1
  rw [hc]
  refine Finset.sum_eq_zero fun b hb => ?_
  have := hz b
  rw [hc, Preadditive.sum_comp, Finset.sum_eq_single b] at this
  · rw [Category.assoc, ← Functor.map_comp, Sigma.ι_π_eq_id, CategoryTheory.Functor.map_id,
      Category.comp_id] at this
    rw [this, zero_comp]
  · intro i _ hi
    rw [Category.assoc, ← Functor.map_comp, Sigma.ι_π_of_ne _ hi, Functor.map_zero, comp_zero]
  · intro hn
    exact absurd hb hn

lemma lift_stage (F : ℕ ⥤ C) (Y : C) (q : (∐ fun n => F.obj n) ⟶ Y)
    (d : Y ⟶ (∐ fun n => F.obj n)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (oneSubShift F) q d ∈ distTriang C) {S : C} (hS : IsCompactObject S)
    (f : S ⟶ Y) : ∃ (n : ℕ) (g : S ⟶ F.obj n), f = g ≫ incl F q n := by
  have hq : oneSubShift F ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hd : d ≫ (oneSubShift F)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  have hfd : f ≫ d = 0 := shift_oss_injective F hS _ (by rw [Category.assoc, hd, comp_zero])
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ hT f hfd
  change S ⟶ ∐ fun n => F.obj n at g
  change f = g ≫ q at hg
  obtain ⟨N, c, hc⟩ := hS _ g
  refine ⟨N, ∑ i ∈ (Finset.range N).attach,
    c i.1 ≫ F.map (homOfLE (Finset.mem_range.1 i.2).le), ?_⟩
  rw [hg, hc, Preadditive.sum_comp, Preadditive.sum_comp, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc, Category.assoc, incl_map F q hq]
  rfl

lemma vanish_stage (F : ℕ ⥤ C) (Y : C) (q : (∐ fun n => F.obj n) ⟶ Y)
    (d : Y ⟶ (∐ fun n => F.obj n)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (oneSubShift F) q d ∈ distTriang C) {S : C} (hS : IsCompactObject S)
    (n : ℕ) (g : S ⟶ F.obj n) (h0 : g ≫ incl F q n = 0) :
    ∃ (l : ℕ) (hn : n ≤ l), g ≫ F.map (homOfLE hn) = 0 := by
  obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ _ hT (g ≫ Sigma.ι (fun n => F.obj n) n)
    ((Category.assoc _ _ _).trans h0)
  change S ⟶ ∐ fun n => F.obj n at k
  change g ≫ Sigma.ι (fun n => F.obj n) n = k ≫ oneSubShift F at hk
  obtain ⟨N, hN, -⟩ := compact_normal hS _ k
  have hsucc : ∀ j, k ≫ Sigma.π (fun n => F.obj n) (j + 1) =
      (k ≫ Sigma.π (fun n => F.obj n) j) ≫ step F j +
        g ≫ Sigma.ι (fun n => F.obj n) n ≫ Sigma.π (fun n => F.obj n) (j + 1) := by
    intro j
    have hk2 := congrArg (fun t => t ≫ Sigma.π (fun n => F.obj n) (j + 1)) hk
    simp only [Category.assoc] at hk2
    rw [oss_succ, Preadditive.comp_sub] at hk2
    rw [hk2, Category.assoc]
    abel
  have hlow : ∀ j, j < n → k ≫ Sigma.π (fun n => F.obj n) j = 0 := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [← oss_zero, ← Category.assoc, ← hk, Category.assoc,
        Sigma.ι_π_of_ne (fun n => F.obj n) (by omega), comp_zero]
    | succ j ih =>
      intro hj
      rw [hsucc, ih (by omega), zero_comp, Sigma.ι_π_of_ne (fun n => F.obj n) (by omega),
        comp_zero, add_zero]
  have hdiag : k ≫ Sigma.π (fun n => F.obj n) n = g := by
    cases n with
    | zero =>
      rw [← oss_zero, ← Category.assoc, ← hk, Category.assoc, Sigma.ι_π_eq_id, Category.comp_id]
    | succ n =>
      rw [hsucc, hlow n (by omega), zero_comp, Sigma.ι_π_eq_id, Category.comp_id, zero_add]
  have hhigh : ∀ m (hm : n ≤ m), k ≫ Sigma.π (fun n => F.obj n) m = g ≫ F.map (homOfLE hm) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have : homOfLE (le_refl n) = 𝟙 n := Subsingleton.elim _ _
      rw [this, F.map_id, Category.comp_id, hdiag]
    | succ m hm ih =>
      have : homOfLE (Nat.le_succ_of_le hm) = homOfLE hm ≫ homOfLE m.le_succ :=
        Subsingleton.elim _ _
      rw [hsucc, ih, Sigma.ι_π_of_ne (fun n => F.obj n) (by omega), comp_zero, add_zero, this,
        F.map_comp, Category.assoc]
  exact ⟨max n N, le_max_left _ _, by rw [← hhigh, hN _ (le_max_right _ _)]⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_247234.main := by
  intro C _ _ _ _ _ _ _ F Y q d hT U hU k
  have hS : IsCompactObject (U⟦k⟧) := compact_shift hU k
  have hq : oneSubShift F ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hT
  refine ⟨hS, fun f => lift_stage F Y q d hT hS f, ?_, ?_⟩
  · intro n m g g' h
    have hn := le_max_left n m
    have hm := le_max_right n m
    obtain ⟨l, hl, h0⟩ := vanish_stage F Y q d hT hS (max n m)
      (g ≫ F.map (homOfLE hn) - g' ≫ F.map (homOfLE hm)) (by
        rw [Preadditive.sub_comp, Category.assoc, Category.assoc, incl_map F q hq,
          incl_map F q hq, h, sub_self])
    refine ⟨l, hn.trans hl, hm.trans hl, ?_⟩
    rw [Preadditive.sub_comp, sub_eq_zero, Category.assoc, Category.assoc, ← F.map_comp,
      ← F.map_comp] at h0
    exact h0
  · intro V t P hP a ha
    obtain ⟨f, hf⟩ := hP a ha
    obtain ⟨n, g, hg⟩ := lift_stage F Y q d hT hS f
    exact ⟨n, g, by rw [← hf, hg, Category.assoc]⟩
