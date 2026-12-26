import OMAStatements.S_mo_514115

namespace OMA.P_mo_514115

open OMA.S_mo_514115 Cardinal

universe u

lemma mem_cover {B : Type u} [CompleteBooleanAlgebra B] {I J : Type u} {f : I → J → B} (hf : IsName f) {g : I → Set J}
    (hg : ⨅ i, ⨆ j ∈ g i, f i j = ⊤) {i : I} {j : J} (h : f i j ≠ ⊥) : j ∈ g i := by
  by_contra hj
  apply h
  have h1 : ⨆ k ∈ g i, f i k = ⊤ := (iInf_eq_top.1 hg) i
  rw [← inf_top_eq (f i j), ← h1, inf_iSup_eq]
  refine iSup_eq_bot.2 fun k => ?_
  rw [inf_iSup_eq]
  refine iSup_eq_bot.2 fun hk => hf.1 i j k ?_
  rintro rfl
  exact hj hk

lemma covers_iff (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : Covers κ B ↔ ChainCondition κ B := by
  classical
  constructor
  · intro h A hA hd
    let f : PUnit.{u + 1} → Option A → B := fun _ o => o.elim (sSup A)ᶜ Subtype.val
    have hf : IsName f := by
      refine ⟨?_, fun _ => ?_⟩
      · have h0 : ∀ a : A, (a : B) ⊓ (sSup A)ᶜ = ⊥ := fun a =>
          (disjoint_compl_right.mono_left (le_sSup a.2)).eq_bot
        rintro _ (_ | a) (_ | b) hab
        · exact absurd rfl hab
        · exact (inf_comm _ _).trans (h0 b)
        · exact h0 a
        · refine (hd a.2 b.2 ?_).eq_bot
          intro e
          exact hab (congrArg some (Subtype.ext e))
      · rw [iSup_option]
        show (sSup A)ᶜ ⊔ ⨆ a : A, (a : B) = ⊤
        rw [← sSup_eq_iSup', compl_sup_eq_top]
    obtain ⟨g, h1, h2⟩ := h _ _ f hf
    refine lt_of_le_of_lt ?_ (h1 PUnit.unit)
    refine mk_le_of_injective (f := fun a : A => (⟨some a, mem_cover hf h2 (hA a a.2)⟩ : g PUnit.unit)) ?_
    intro a b hab
    exact Option.some_injective _ (congrArg Subtype.val hab)
  · intro h I J f hf
    refine ⟨fun i => {j | f i j ≠ ⊥}, fun i => ?_, iInf_eq_top.2 fun i => ?_⟩
    · have hinj : Set.InjOn (f i) {j | f i j ≠ ⊥} := by
        intro j hj k _ e
        by_contra hne
        have := hf.1 i j k hne
        rw [← e, inf_idem] at this
        exact hj this
      rw [← mk_image_eq_of_injOn _ _ hinj]
      refine h _ ?_ ?_
      · rintro _ ⟨j, hj, rfl⟩; exact hj
      · rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩ hne
        exact disjoint_iff.2 (hf.1 i j k fun e => hne (by rw [e]))
    · rw [eq_top_iff, ← hf.2 i]
      refine iSup_le fun j => ?_
      by_cases hj : f i j = ⊥
      · rw [hj]; exact bot_le
      · exact le_iSup₂ (f := fun j (_ : j ∈ {j | f i j ≠ ⊥}) => f i j) j hj

theorem OMA_main : type_of% @OMA.S_mo_514115.main.{u} := by
  refine ⟨fun κ B _ => covers_iff κ B, fun B _ => (covers_iff _ B).2 fun A _ _ => Order.lt_succ_of_le (mk_set_le A),
    fun κ J => ?_, fun κ A B _ _ h hi hB => ?_, fun κ B _ _ hκ hB I J f hf hI hJ hs => ?_⟩
  · rw [covers_iff]
    constructor
    · intro h
      have hinj : Function.Injective (fun j : J => ({j} : Set J)) := Set.singleton_injective
      rw [← mk_range_eq _ hinj]
      refine h _ ?_ ?_
      · rintro _ ⟨j, rfl⟩; exact Set.singleton_ne_empty j
      · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hne
        exact Set.disjoint_singleton.2 fun e => hne (by rw [e])
    · intro h A hA hd
      refine lt_of_le_of_lt ?_ h
      choose c hc using fun a : A => Set.nonempty_iff_ne_empty.2 (hA a a.2)
      refine mk_le_of_injective (f := c) ?_
      intro a b e
      by_contra hne
      have := hd a.2 b.2 (fun h => hne (Subtype.ext h))
      exact Set.disjoint_left.1 this (hc a) (e ▸ hc b)
  · rw [covers_iff] at hB ⊢
    intro S hS hd
    rw [← mk_image_eq (s := S) hi]
    refine hB _ ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩ h0
      exact hS a ha (hi (h0.trans (map_bot h).symm))
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      have : a ⊓ b = ⊥ := (hd ha hb fun e => hne (by rw [e])).eq_bot
      refine disjoint_iff.2 ?_
      show h a ⊓ h b = ⊥
      rw [← map_inf, this, map_bot]
  · obtain ⟨g, h1, h2⟩ := hB I J f hf
    have hU : (⋃ i, g i) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro j
      have : ∃ i, f i j ≠ ⊥ := by
        by_contra hc
        push Not at hc
        have h3 := hs j
        simp only [hc, iSup_bot] at h3
        exact bot_ne_top h3
      obtain ⟨i, hi⟩ := this
      exact Set.mem_iUnion.2 ⟨i, mem_cover hf h2 hi⟩
    have h3 : #J < κ := by
      rw [← mk_univ, ← hU]
      refine (mk_iUnion_le_sum_mk).trans_lt ?_
      exact sum_lt_of_isRegular hκ hI h1
    exact absurd h3 (not_lt.2 hJ)

end OMA.P_mo_514115

theorem OMA.solution : type_of% @OMA.S_mo_514115.main := OMA.P_mo_514115.OMA_main
