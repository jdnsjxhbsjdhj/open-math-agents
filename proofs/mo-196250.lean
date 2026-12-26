import OMAStatements.S_mo_196250

open OMA.S_mo_196250 Cardinal

namespace OMA.P_mo_196250

universe u

theorem ideal_compat {X : Type u} (I : ProperIdeal X) (S T : IdealForcing I) :
    @Compatible _ (idealForcingPreorder I) S T ↔ S.1 ∩ T.1 ∉ I.mem := by
  constructor
  · rintro ⟨R, hRS, hRT⟩ hST
    change R.1 \ S.1 ∈ I.mem at hRS
    change R.1 \ T.1 ∈ I.mem at hRT
    apply R.2 (I.subset_mem _ (I.union_mem hST (I.union_mem hRS hRT)))
    intro x hx
    by_cases hs : x ∈ S.1
    · by_cases ht : x ∈ T.1
      · exact Or.inl ⟨hs, ht⟩
      · exact Or.inr (Or.inr ⟨hx, ht⟩)
    · exact Or.inr (Or.inl ⟨hx, hs⟩)
  · intro h
    refine ⟨⟨S.1 ∩ T.1, h⟩, ?_, ?_⟩
    · change (S.1 ∩ T.1) \ S.1 ∈ I.mem
      exact I.subset_mem (fun _ hx => (hx.2 hx.1.1).elim) I.empty_mem
    · change (S.1 ∩ T.1) \ T.1 ∈ I.mem
      exact I.subset_mem (fun _ hx => (hx.2 hx.1.2).elim) I.empty_mem

theorem indexed_bound {P α : Type u} [Preorder P] {κ : Cardinal.{u}}
    (h : HasChainCondition P κ) (f : α → P)
    (hf : ∀ i j, i ≠ j → ¬ Compatible (f i) (f j)) : #α < κ := by
  have hinj : Function.Injective f := by
    intro i j e
    by_contra hn
    exact hf i j hn ⟨f i, le_rfl, e ▸ le_rfl⟩
  rw [← mk_range_eq f hinj]
  apply h
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hn
  exact hf i j (fun e => hn (congrArg f e))

theorem values_bound {P Y : Type u} [Preorder P] {κ : Cardinal.{u}}
    (R : P → Y → Prop) (p : P) (hc : HasChainCondition P κ)
    (hr : IsFunctionalForcingRel R) : #(PossibleValues R p) < κ := by
  classical
  have hex (y : PossibleValues R p) : ∃ q, R q y.1 :=
    let ⟨q, _, h⟩ := y.2
    ⟨q, h⟩
  choose f hf using hex
  apply indexed_bound hc f
  rintro a b hn ⟨r, ha, hb⟩
  exact hn (Subtype.ext (hr.2 (hr.1 ha (hf a)) (hr.1 hb (hf b))))

theorem density {M I : Type u} {T : I → Type u} {μ : Cardinal.{u}}
    (hμ : aleph0 ≤ μ) (hM : μ ≤ #M) (i : I) (y : T i)
    (p : LevyCollapse M I T μ) :
    ∃ (q : LevyCollapse M I T μ) (m : M),
      @LE.le _ levyCollapsePreorder.toLE q p ∧ q.fn i m = some y := by
  classical
  let S : Set (I × M) := {x | (p.fn x.1 x.2).isSome}
  have hm : ∃ m : M, p.fn i m = none := by
    by_contra! hn
    let f (m : M) : S := ⟨(i, m), by
      change (p.fn i m).isSome = true
      cases h : p.fn i m with
      | none => exact (hn m h).elim
      | some z => rfl⟩
    have hi : Function.Injective f := fun _ _ e => congrArg (fun x : S => x.1.2) e
    exact (not_lt_of_ge (hM.trans (mk_le_of_injective hi))) p.small_supp
  obtain ⟨m, hm⟩ := hm
  let g := Function.update p.fn i (Function.update (p.fn i) m (some y))
  have he (j : I) (n : M) (h : (j, n) ≠ (i, m)) : g j n = p.fn j n := by
    by_cases hj : j = i
    · subst j
      have hn : n ≠ m := fun e => h (by rw [e])
      simp [g, Function.update_of_ne hn]
    · simp [g, Function.update_of_ne hj]
  refine ⟨⟨g, ?_⟩, m, ?_, by simp [g]⟩
  · apply (mk_le_mk_of_subset (t := insert (i, m) S) ?_).trans_lt
      (mk_insert_le.trans_lt (add_lt_of_lt hμ p.small_supp (one_lt_aleph0.trans_le hμ)))
    rintro ⟨j, n⟩ hx
    rw [Set.mem_insert_iff]
    by_cases h : (j, n) = (i, m)
    · exact Or.inl h
    · exact Or.inr (show (p.fn j n).isSome = true from he j n h ▸ hx)
  · intro j n z hz
    by_cases h : (j, n) = (i, m)
    · have hj := congrArg Prod.fst h
      have hn := congrArg Prod.snd h
      dsimp at hj hn
      subst j
      subst n
      rw [hm] at hz
      contradiction
    · exact (he j n h).trans hz

theorem closure {M I J : Type u} {T : I → Type u} {μ : Cardinal.{u}} [LinearOrder J]
    (hμ : μ.IsRegular) (hJ : #J < μ) (c : J → LevyCollapse M I T μ)
    (hc : ∀ j k, j ≤ k → @LE.le _ levyCollapsePreorder.toLE (c k) (c j)) :
    ∃ q : LevyCollapse M I T μ, ∀ j, @LE.le _ levyCollapsePreorder.toLE q (c j) := by
  classical
  let g (i : I) (m : M) : Option (T i) :=
    if h : ∃ y, ∃ j, (c j).fn i m = some y then some h.choose else none
  refine ⟨⟨g, ?_⟩, ?_⟩
  · let S (j : J) : Set (I × M) := {x | ((c j).fn x.1 x.2).isSome}
    apply (mk_le_mk_of_subset (t := ⋃ j, S j) ?_).trans_lt
      ((card_iUnion_lt_iff_forall_of_isRegular hμ hJ).2 (fun j => (c j).small_supp))
    rintro ⟨i, m⟩ hx
    change (g i m).isSome = true at hx
    unfold g at hx
    split at hx
    · rename_i h
      obtain ⟨j, hj⟩ := h.choose_spec
      exact Set.mem_iUnion.mpr ⟨j, by change ((c j).fn i m).isSome = true; simp [hj]⟩
    · contradiction
  · intro j i m y hy
    have h : ∃ z, ∃ k, (c k).fn i m = some z := ⟨y, j, hy⟩
    change g i m = some y
    rw [show g i m = some h.choose from dif_pos h]
    obtain ⟨k, hk⟩ := h.choose_spec
    rcases le_total j k with hjk | hkj
    · exact hk.symm.trans (hc j k hjk i m y hy)
    · exact (hc k j hkj i m h.choose hk).symm.trans hy

end OMA.P_mo_196250

open OMA.P_mo_196250

theorem OMA.solution : type_of% @OMA.S_mo_196250.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, values_bound, ?_, ?_, ?_⟩
  · intro X I κ
    letI := idealForcingPreorder I
    change (∀ S T : IdealForcing I, Compatible S T ↔ _) ∧
      (HasChainCondition (IdealForcing I) κ ↔ IsSaturated I κ)
    refine ⟨ideal_compat I, ?_, ?_⟩
    · intro hc A hp hd
      exact indexed_bound hc (fun S : A => (⟨S.1, hp S.1 S.2⟩ : IdealForcing I))
        (fun S T hn h => (ideal_compat I _ _).1 h (hd S.2 T.2 (fun e => hn (Subtype.ext e))))
    · intro hs A ha
      let f : IdealForcing I → Set X := Subtype.val
      have hi : Function.Injective f := fun _ _ h => Subtype.ext h
      rw [← mk_image_eq hi (s := A)]
      apply hs
      · rintro _ ⟨S, _, rfl⟩
        exact S.2
      · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ hn
        by_contra h
        exact ha hS hT (fun e => hn (congrArg f e)) ((ideal_compat I S T).2 h)
  · intro P _ D κ hd
    constructor
    · intro h A ha
      have hex (p : A) : ∃ q : D, q.1 ≤ p.1 := by
        obtain ⟨q, hq, hqp⟩ := hd p.1
        exact ⟨⟨q, hq⟩, hqp⟩
      choose f hf using hex
      apply indexed_bound h f
      rintro p q hn ⟨r, hp, hq⟩
      exact ha p.2 q.2 (fun e => hn (Subtype.ext e))
        ⟨r.1, le_trans hp (hf p), le_trans hq (hf q)⟩
    · intro h A ha
      exact indexed_bound h (fun p : A => p.1.1) (by
        rintro p q hn ⟨r, hp, hq⟩
        obtain ⟨s, hs, hsr⟩ := hd r
        have hps : s ≤ p.1.1 := le_trans hsr hp
        have hqs : s ≤ q.1.1 := le_trans hsr hq
        exact ha p.2 q.2 (fun e => hn (Subtype.ext e)) ⟨⟨s, hs⟩, hps, hqs⟩)
  · intro P α _ f hf h
    exact (lt_irrefl _) (indexed_bound h f hf)
  · intro X α I S hp hd
    letI := idealForcingPreorder I
    change ¬ HasChainCondition (IdealForcing I) (#α)
    intro h
    apply (lt_irrefl _) (indexed_bound h (fun i => (⟨S i, hp i⟩ : IdealForcing I)) ?_)
    intro i j hij hc
    apply (ideal_compat I _ _).1 hc
    rw [show S i ∩ S j = ∅ from Set.disjoint_iff_inter_eq_empty.mp (hd i j hij)]
    exact I.empty_mem
  · intro P Y I _ κ lam R p hc hle hreg hI hR
    exact (card_iUnion_lt_iff_forall_of_isRegular hreg hI).2
      (fun i => (values_bound (R i) p hc (hR i)).trans_le hle)
  · exact fun hμ hM => density hμ hM
  · exact fun hμ hJ => closure hμ hJ
