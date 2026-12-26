import OMAStatements.S_mo_347778

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped MonoidalCategory

namespace OMA.S_mo_347778

/-- 切开含叶最多的一条内边。其余内边或在切下的子树内，或与它不交。
以切下部分的一个叶标号标记新的嫁接点。 -/
private lemma split_tree {I : Inputs} (T : Tree I) (ht : T ≠ corolla I) :
    ∃ (J K : Inputs) (U : Tree J) (i : ℕ) (V : Tree K),
      Graft U i V T ∧ J.val.card < I.val.card ∧ K.val.card < I.val.card := by
  have hn : T.val.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h =>
    ht (Subtype.ext h)
  obtain ⟨k, hk, hmax⟩ := T.val.exists_max_image Finset.card hn
  obtain ⟨hk₂, hkI⟩ := T.property.1 k hk
  have hlt := Finset.card_lt_card hkI
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < k.card by omega)
  have hi' : i ∉ I.val \ k := fun h => (Finset.mem_sdiff.mp h).2 hi
  have hj : (insert i (I.val \ k)).card = I.val.card - k.card + 1 := by
    rw [Finset.card_insert_of_notMem hi', Finset.card_sdiff_of_subset hkI.1]
  let J : Inputs := ⟨insert i (I.val \ k), by omega⟩
  let K : Inputs := ⟨k, hk₂⟩
  let upper := T.val.filter (fun e => Disjoint e k)
  let lower := T.val.filter (fun e => e ⊂ k)
  have hupper : ∀ e ∈ upper, i ∉ e := by
    intro e he h
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 h hi
  have hU : ∀ e ∈ upper, 2 ≤ e.card ∧ e ⊂ J.val := by
    intro e he
    obtain ⟨heT, hd⟩ := Finset.mem_filter.mp he
    obtain ⟨he₂, heI⟩ := T.property.1 e heT
    have hs : e ⊆ I.val \ k := Finset.subset_sdiff.mpr ⟨heI.1, hd⟩
    exact ⟨he₂, fun _ hx => Finset.mem_insert_of_mem (hs hx),
      fun h => hupper e he (h (Finset.mem_insert_self _ _))⟩
  let U : Tree J := ⟨upper, hU, fun e he d hd =>
    T.property.2 e (Finset.mem_filter.mp he).1 d (Finset.mem_filter.mp hd).1⟩
  let V : Tree K := ⟨lower, fun e he =>
    ⟨(T.property.1 e (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩,
    fun e he d hd => T.property.2 e (Finset.mem_filter.mp he).1 d (Finset.mem_filter.mp hd).1⟩
  refine ⟨J, K, U, i, V, ?_, ?_, hlt⟩
  · have he : J.val.erase i = I.val \ k := Finset.erase_insert hi'
    refine ⟨Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
    · rw [he]
      exact Finset.disjoint_sdiff.symm
    · rw [he]
      exact (Finset.sdiff_union_of_subset hkI.1).symm
    · have him : U.val.image (fun e => if i ∈ e then (e.erase i) ∪ K.val else e) = upper := by
        refine (Finset.image_congr (g := id) (s := U.val) ?_).trans Finset.image_id
        intro e he
        exact if_neg (hupper e he)
      rw [him]
      change T.val = insert k (lower ∪ upper)
      ext e
      simp only [lower, upper, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro he
        rcases T.property.2 e he k hk with h | h | h
        · by_cases heq : k ⊆ e
          · exact Or.inl (Finset.Subset.antisymm h heq)
          · exact Or.inr (Or.inl ⟨he, h, heq⟩)
        · exact Or.inl (Finset.eq_of_subset_of_card_le h (hmax e he)).symm
        · exact Or.inr (Or.inr ⟨he, h⟩)
      · rintro (rfl | ⟨he, _⟩ | ⟨he, _⟩)
        · exact hk
        · exact he
        · exact he
  · change (insert i (I.val \ k)).card < I.val.card
    omega

/-- 先在较小元数上归纳，再用同一元数的全部非单顶点树处理单顶点树。 -/
private lemma tree_induction (p : ∀ I, Tree I → Prop)
    (graft : ∀ (I J K : Inputs) (U : Tree J) (i : ℕ) (V : Tree K) (T : Tree I),
      Graft U i V T → p J U → p K V → p I T)
    (step : ∀ I, (∀ T : Tree I, T ≠ corolla I → p I T) → p I (corolla I)) :
    ∀ I T, p I T := by
  suffices h : ∀ n : ℕ, ∀ I : Inputs, I.val.card = n → ∀ T, p I T from
    fun I => h _ I rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I hn
    have proper : ∀ T : Tree I, T ≠ corolla I → p I T := by
      intro T ht
      obtain ⟨J, K, U, i, V, hg, hj, hk⟩ := split_tree T ht
      exact graft I J K U i V T hg (ih _ (hj.trans_eq hn) J rfl U)
        (ih _ (hk.trans_eq hn) K rfl V)
    intro T
    by_cases ht : T = corolla I
    · subst T
      exact step I proper
    · exact proper T ht

open CategoryTheory.Functor

/-- 满忠实嵌入的函子性替换在局部化后给出拟逆。
这里的替换箭头由替换对象指向原对象。 -/
private lemma localization_of_replacement {P A C : Type*}
    [Category* P] [Category* A] [Category* C]
    (incl : A ⥤ P) [incl.Full] [incl.Faithful] (cobar : Inputs → P ⥤ C)
    (R : P ⥤ A) (ε : R ⋙ incl ⟶ 𝟭 P)
    (hε : ∀ X I, IsIso ((cobar I).map (ε.app X))) :
    let W : MorphismProperty P := fun _ _ f => ∀ I, IsIso ((cobar I).map f)
    (incl ⋙ W.Q).IsLocalization (W.inverseImage incl) := by
  intro W
  let V := W.inverseImage incl
  let F : LocalizerMorphism V W := LocalizerMorphism.ofEq (F := incl) rfl
  have hR : W ≤ V.inverseImage R := by
    intro X Y f hf I
    have : IsIso (whiskerRight ε (cobar I)) :=
      (NatTrans.isIso_iff_isIso_app _).mpr fun Z => hε Z I
    exact (NatIso.isIso_map_iff (asIso (whiskerRight ε (cobar I))) f).mpr (hf I)
  let G : LocalizerMorphism W V := ⟨R, hR⟩
  -- 将替换限制到满子范畴。
  let δ : incl ⋙ R ⟶ 𝟭 A :=
    ((whiskeringRight A A P).obj incl).preimage (whiskerLeft incl ε)
  have hδ : ∀ X, V (δ.app X) := by
    intro X
    have h : incl.map (δ.app X) = ε.app (incl.obj X) :=
      NatTrans.congr_app (((whiskeringRight A A P).obj incl).map_preimage
        (X := incl ⋙ R) (Y := 𝟭 A) (whiskerLeft incl ε)) X
    change W (incl.map (δ.app X))
    rw [h]
    exact hε _
  have eA : IsIso (whiskerRight δ V.Q) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun X => Localization.inverts V.Q V _ (hδ X)
  have eP : IsIso (whiskerRight ε W.Q) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun X => Localization.inverts W.Q W _ (hε X)
  let a := asIso (whiskerRight δ V.Q)
  let b := asIso (whiskerRight ε W.Q)
  have hF : F.IsLocalizedEquivalence := by
    constructor
    let liftF := F.liftingLocalizedFunctor V.Q W.Q
    let liftG := G.liftingLocalizedFunctor W.Q V.Q
    refine (Localization.equivalence V.Q V W.Q W (F.functor ⋙ W.Q)
      (F.localizedFunctor V.Q W.Q) (G.functor ⋙ V.Q)
      (G.localizedFunctor W.Q V.Q) ?_ ?_).isEquivalence_functor
    · exact Functor.associator _ _ _ ≪≫
        isoWhiskerLeft _ (Localization.Lifting.iso W.Q W (G.functor ⋙ V.Q)
          (G.localizedFunctor W.Q V.Q)) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        a ≪≫ Functor.leftUnitor V.Q
    · exact Functor.associator _ _ _ ≪≫
        isoWhiskerLeft _ (Localization.Lifting.iso V.Q V (F.functor ⋙ W.Q)
          (F.localizedFunctor V.Q W.Q)) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        b ≪≫ Functor.leftUnitor W.Q
  exact LocalizerMorphism.IsLocalizedEquivalence.isLocalization F W.Q

end OMA.S_mo_347778

open OMA.S_mo_347778 renaming Tree → ReducedTree
open OMA.S_mo_347778 (Inputs corolla tree_induction localization_of_replacement)

theorem OMA.solution : type_of% @OMA.S_mo_347778.main := by
  intro P A C _ _ _ _ _ _ _ _ _ incl _ _ cobar ev D R ε
    hε hgraft hdist hmid hlast hproper W V S
  -- 自然嫁接同构把两个较小树上的同构传到合成树上。
  have propagate (X Y : A) (f : X ⟶ Y)
      (step : ∀ I, (∀ T : ReducedTree I, T ≠ corolla I → IsIso ((ev I T).map f)) →
        IsIso ((ev I (corolla I)).map f)) : V f := by
    apply tree_induction (fun I T => IsIso ((ev I T).map f)) _ step
    intro I J K U i B T h hU hB
    obtain ⟨e⟩ := hgraft I J K U i B T h
    apply (NatIso.isIso_map_iff e f).mp
    rw [Monoidal.tensorObj_map]
    have : IsIso ((ev J U).map f) := hU
    have : IsIso ((ev K B).map f) := hB
    exact MonoidalCategory.tensor_isIso _ _
  -- 在第一项已知为同构时，三角的中间项和末项互相检测同构。
  have detect (X Y : A) (f : X ⟶ Y) (I : Inputs)
      (hp : ∀ T : ReducedTree I, T ≠ corolla I → IsIso ((ev I T).map f)) :
      IsIso ((cobar I).map (incl.map f)) ↔ IsIso ((ev I (corolla I)).map f) := by
    obtain ⟨e₂⟩ := hmid I
    obtain ⟨e₃⟩ := hlast I
    have h₂ : IsIso ((D I).map f).hom₂ ↔ IsIso ((cobar I).map (incl.map f)) :=
      NatIso.isIso_map_iff e₂ f
    have h₃ : IsIso ((D I).map f).hom₃ ↔ IsIso ((ev I (corolla I)).map f) :=
      (NatIso.isIso_map_iff e₃ f).trans
        (isIso_iff_of_reflects_iso ((ev I (corolla I)).map f) (shiftFunctor C (-1 : ℤ)))
    have h₁ := hproper I X Y f hp
    rw [← h₂, ← h₃]
    exact ⟨isIso₃_of_isIso₁₂ _ (hdist I X) (hdist I Y) h₁,
      isIso₂_of_isIso₁₃ _ (hdist I X) (hdist I Y) h₁⟩
  have hVS : V = S := by
    apply MorphismProperty.ext
    intro X Y f
    exact ⟨fun h I => h I (corolla I), fun h => propagate X Y f (fun I _ => h I)⟩
  have hVW : V = W.inverseImage incl := by
    apply MorphismProperty.ext
    intro X Y f
    constructor
    · intro h I
      exact (detect X Y f I (fun T _ => h I T)).mpr (h I (corolla I))
    · intro h
      exact propagate X Y f (fun I hp => (detect X Y f I hp).mp (h I))
  refine ⟨hVS, hVW, ?_⟩
  rw [hVW]
  exact localization_of_replacement incl cobar R ε hε
