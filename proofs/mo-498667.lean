import OMAStatements.S_mo_498667

open OMA.S_mo_498667 Cardinal Ordinal

section Helpers

/-! ### Smallness, ordinal supremum, and regularity helpers -/

private lemma lift_mk_shrink_zero (α : Type 1) [Small.{0} α] :
    Cardinal.lift.{1, 0} #(Shrink.{0} α) = #α := by
  change #(ULift.{1, 0} (Shrink.{0} α)) = #α
  exact Cardinal.mk_congr (Equiv.ulift.trans (equivShrink.{0} α).symm)

private lemma mk_shrink_Iio (α : Ordinal.{0}) :
    #(Shrink.{0} (Set.Iio α)) = α.card := by
  have h : Cardinal.lift.{1, 0} #(Shrink.{0} (Set.Iio α)) = Cardinal.lift.{1, 0} α.card := by
    rw [lift_mk_shrink_zero, Cardinal.mk_Iio_ordinal]
  exact Cardinal.lift_inj.mp h

private lemma small_of_subset_Iio {α : Ordinal.{0}} {A : Set Ordinal.{0}}
    (hA : A ⊆ Set.Iio α) : Small.{0} A :=
  small_of_injective (f := fun x : A => (⟨x.1, hA x.2⟩ : Set.Iio α))
    (fun x y h => Subtype.ext (congrArg (fun z : Set.Iio α => z.1) h))

private lemma bddAbove_range_Iio (α : Ordinal.{0}) (f : Set.Iio α → Ordinal.{0}) :
    BddAbove (Set.range f) :=
  Ordinal.bddAbove_of_small

private lemma cof_ord_eq_of_regular {κ : Cardinal.{0}} (hκ : κ.IsRegular) :
    κ.ord.cof = κ :=
  le_antisymm (Ordinal.cof_ord_le κ) hκ.le_cof_ord

private lemma ord_isSuccLimit_of_regular {κ : Cardinal.{0}} (hκ : κ.IsRegular) :
    Order.IsSuccLimit κ.ord := by
  have hinf : ℵ₀ ≤ κ := hκ.aleph0_le
  have h0lt : (0 : Ordinal.{0}) < κ.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_zero]
    exact lt_of_lt_of_le (by simpa using (Cardinal.natCast_lt_aleph0 (n := 0))) hinf
  refine ⟨fun hmin => not_lt_of_ge (hmin (le_of_lt h0lt)) h0lt, ?_⟩
  intro β hcov
  have hβ_lt : β < κ.ord := hcov.1
  have hsucc : Order.succ β = κ.ord :=
    le_antisymm (Order.succ_le_of_lt hcov.1) (le_of_not_gt fun h => hcov.2 (Order.lt_succ β) h)
  have hcard_lt : β.card < κ := Cardinal.lt_ord.mp hβ_lt
  have hsucc_card : (Order.succ β).card < κ := by
    rw [Order.succ_eq_add_one, Ordinal.card_add, Ordinal.card_one]
    by_cases hfin : β.card < ℵ₀
    · exact lt_of_lt_of_le (Cardinal.add_lt_aleph0 hfin (by simp [Cardinal.natCast_lt_aleph0 (n := 1)])) hinf
    · push Not at hfin
      have h1 : (1 : Cardinal.{0}) ≤ β.card := le_trans Cardinal.one_le_aleph0 hfin
      rw [Cardinal.add_eq_left hfin h1]
      exact hcard_lt
  rw [hsucc, Cardinal.card_ord] at hsucc_card
  exact lt_irrefl κ hsucc_card

private lemma succ_lt_ord_of_regular {κ : Cardinal.{0}} (hκ : κ.IsRegular)
    {α : Ordinal.{0}} (hα : α < κ.ord) : Order.succ α < κ.ord :=
  (ord_isSuccLimit_of_regular hκ).succ_lt hα

private lemma iSup_lt_ord_of_lt_cof {κ : Cardinal.{0}} (hκ : κ.IsRegular)
    {ι : Type} (hι : #ι < κ) (f : ι → Ordinal.{0}) (hf : ∀ i, f i < κ.ord) :
    (⨆ i, f i) < κ.ord := by
  have hcof : κ.ord.cof = κ := cof_ord_eq_of_regular hκ
  have hlt : Cardinal.lift.{0, 0} #ι < (Ordinal.lift.{0, 0} κ.ord).cof := by
    simpa [hcof] using hι
  exact Ordinal.lift_iSup_lt_of_lt_cof hlt hf

private lemma iSup_Iio_lt_ord_of_lt_cof {κ : Cardinal.{0}} (hκ : κ.IsRegular)
    {α : Ordinal.{0}} (hα : α.card < κ) (f : Set.Iio α → Ordinal.{0})
    (hf : ∀ x, f x < κ.ord) :
    (⨆ x : Set.Iio α, f x) < κ.ord := by
  have := Ordinal.small_Iio α
  let e := equivShrink.{0} (Set.Iio α)
  have hEq : (⨆ x : Set.Iio α, f x) = ⨆ i : Shrink.{0} (Set.Iio α), f (e.symm i) :=
    (Equiv.iSup_comp e.symm).symm
  rw [hEq]
  apply iSup_lt_ord_of_lt_cof hκ _ (fun i => f (e.symm i)) (fun i => hf (e.symm i))
  rw [mk_shrink_Iio]
  exact hα

private lemma isSuccLimit_iSup_nat (f : ℕ → Ordinal.{0})
    (hmono : ∀ n, f n < f (n + 1)) :
    Order.IsSuccLimit (⨆ n : ℕ, f n) := by
  have hbdd : BddAbove (Set.range f) := Ordinal.bddAbove_of_small
  have hlt : ∀ n : ℕ, f n < ⨆ k : ℕ, f k := fun n =>
    lt_of_lt_of_le (hmono n) (le_ciSup hbdd (n + 1))
  refine ⟨fun hmin => not_lt_of_ge (hmin (le_of_lt (hlt 0))) (hlt 0), ?_⟩
  intro β hcov
  have hex : ∃ n : ℕ, β < f n := by
    by_contra hall
    push Not at hall
    exact not_lt_of_ge (ciSup_le hall) hcov.1
  rcases hex with ⟨n, hn⟩
  exact hcov.2 hn (hlt n)

/-! ### Part 1: Club filter, `NS_κ`, and Fodor's Pressing-Down Lemma -/

private lemma isClub_Ioo {κ : Cardinal.{0}} (hκ : κ.IsRegular)
    {α : Ordinal.{0}} (hα : α < κ.ord) :
    IsClub κ.ord {γ : Ordinal.{0} | α < γ ∧ γ < κ.ord} := by
  refine ⟨fun _ h => h.2, ?_, ?_⟩
  · intro β hβ
    refine ⟨Order.succ (max α β), ⟨?_, ?_⟩, ?_⟩
    · exact lt_of_le_of_lt (le_max_left α β) (Order.lt_succ _)
    · exact succ_lt_ord_of_regular hκ (max_lt hα hβ)
    · exact lt_of_le_of_lt (le_max_right α β) (Order.lt_succ _)
  · intro γ hγ hlim hunb
    refine ⟨?_, hγ⟩
    rcases hunb 0 hlim.bot_lt with ⟨δ, hδ, _, hδγ⟩
    exact lt_trans hδ.1 hδγ

private lemma isClub_iInter {κ : Cardinal.{0}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {ι : Type} (hι : #ι < κ) (C : ι → Set Ordinal.{0})
    (hC : ∀ i, IsClub κ.ord (C i)) :
    IsClub κ.ord (Set.Iio κ.ord ∩ ⋂ i, C i) := by
  refine ⟨Set.inter_subset_left, ?_, ?_⟩
  · intro β hβ
    have hstep : ∀ η : Ordinal.{0}, η < κ.ord →
        ∃ η' : Ordinal.{0}, η < η' ∧ η' < κ.ord ∧
          ∀ i, ∃ δ ∈ C i, η < δ ∧ δ ≤ η' := by
      intro η hη
      have hchoose : ∀ i : ι, ∃ δ ∈ C i, η < δ := fun i => (hC i).2.1 η hη
      choose δ hδC hδgt using hchoose
      have hδlt : ∀ i, δ i < κ.ord := fun i => (hC i).1 (hδC i)
      let supδ : Ordinal.{0} := ⨆ i, δ i
      have hsup_lt : supδ < κ.ord := iSup_lt_ord_of_lt_cof hκ hι δ hδlt
      let η' : Ordinal.{0} := max (Order.succ η) supδ
      refine ⟨η', lt_of_lt_of_le (Order.lt_succ η) (le_max_left _ _),
        max_lt (succ_lt_ord_of_regular hκ hη) hsup_lt, ?_⟩
      intro i
      refine ⟨δ i, hδC i, hδgt i, le_trans ?_ (le_max_right _ _)⟩
      exact le_ciSup Ordinal.bddAbove_of_small i
    let next : {η : Ordinal.{0} // η < κ.ord} → {η : Ordinal.{0} // η < κ.ord} :=
      fun x =>
        let h := hstep x.1 x.2
        ⟨Classical.choose h, (Classical.choose_spec h).2.1⟩
    let seq : ℕ → {η : Ordinal.{0} // η < κ.ord} := fun n => Nat.rec ⟨β, hβ⟩ (fun _ x => next x) n
    have hseq_mono : ∀ n, (seq n).1 < (seq (n + 1)).1 := fun n =>
      (Classical.choose_spec (hstep (seq n).1 (seq n).2)).1
    have hseq_mem : ∀ n i, ∃ δ ∈ C i, (seq n).1 < δ ∧ δ ≤ (seq (n + 1)).1 := fun n i =>
      (Classical.choose_spec (hstep (seq n).1 (seq n).2)).2.2 i
    let γ : Ordinal.{0} := ⨆ n : ℕ, (seq n).1
    have hγ_lt : γ < κ.ord := by
      apply iSup_lt_ord_of_lt_cof hκ _ (fun n => (seq n).1) (fun n => (seq n).2)
      simpa [Cardinal.mk_nat] using hunc
    have hγ_lim : Order.IsSuccLimit γ := isSuccLimit_iSup_nat (fun n => (seq n).1) hseq_mono
    have hbdd : BddAbove (Set.range fun n : ℕ => (seq n).1) := Ordinal.bddAbove_of_small
    have hseq_lt_γ : ∀ n, (seq n).1 < γ := fun n =>
      lt_of_lt_of_le (hseq_mono n) (le_ciSup hbdd (n + 1))
    have hβ_lt_γ : β < γ := hseq_lt_γ 0
    have hγ_in : ∀ i, γ ∈ C i := by
      intro i
      apply (hC i).2.2 γ hγ_lt hγ_lim
      intro η hη
      have hex : ∃ n : ℕ, η < (seq n).1 := by
        by_contra hall
        push Not at hall
        exact not_lt_of_ge (ciSup_le hall) hη
      rcases hex with ⟨n, hn⟩
      rcases hseq_mem n i with ⟨δ, hδC, hδgt, hδle⟩
      exact ⟨δ, hδC, lt_trans hn hδgt, lt_of_le_of_lt hδle (hseq_lt_γ (n + 1))⟩
    exact ⟨γ, ⟨hγ_lt, Set.mem_iInter.mpr hγ_in⟩, hβ_lt_γ⟩
  · intro γ hγ hlim hunb
    refine ⟨hγ, Set.mem_iInter.mpr fun i => ?_⟩
    apply (hC i).2.2 γ hγ hlim
    intro β hβ
    rcases hunb β hβ with ⟨α, ⟨_, hαi⟩, hβα, hαγ⟩
    exact ⟨α, Set.mem_iInter.mp hαi i, hβα, hαγ⟩

private lemma isClub_diagInter {κ : Cardinal.{0}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    (C : Ordinal.{0} → Set Ordinal.{0}) (hC : ∀ α < κ.ord, IsClub κ.ord (C α)) :
    IsClub κ.ord {γ : Ordinal.{0} | γ < κ.ord ∧ ∀ α < γ, γ ∈ C α} := by
  refine ⟨fun _ h => h.1, ?_, ?_⟩
  · intro β hβ
    have hstep : ∀ η : Ordinal.{0}, η < κ.ord →
        ∃ η' : Ordinal.{0}, η < η' ∧ η' < κ.ord ∧ ∀ α < η, η' ∈ C α := by
      intro η hη
      have := Ordinal.small_Iio η
      let e := equivShrink.{0} (Set.Iio η)
      have hcard : #(Shrink.{0} (Set.Iio η)) < κ := by
        rw [mk_shrink_Iio]
        exact Cardinal.lt_ord.mp hη
      have hclub := isClub_iInter hκ hunc hcard
        (fun i : Shrink.{0} (Set.Iio η) => C (e.symm i).1)
        (fun i => hC (e.symm i).1 (lt_trans (e.symm i).2 hη))
      rcases hclub.2.1 η hη with ⟨η', ⟨hη'lt, hη'in⟩, hηgt⟩
      refine ⟨η', hηgt, hη'lt, fun α hα => ?_⟩
      have hmem := Set.mem_iInter.mp hη'in (e ⟨α, hα⟩)
      simpa using hmem
    let next : {η : Ordinal.{0} // η < κ.ord} → {η : Ordinal.{0} // η < κ.ord} :=
      fun x =>
        let h := hstep x.1 x.2
        ⟨Classical.choose h, (Classical.choose_spec h).2.1⟩
    let seq : ℕ → {η : Ordinal.{0} // η < κ.ord} := fun n => Nat.rec ⟨β, hβ⟩ (fun _ x => next x) n
    have hseq_mono : ∀ n, (seq n).1 < (seq (n + 1)).1 := fun n =>
      (Classical.choose_spec (hstep (seq n).1 (seq n).2)).1
    have hseq_in : ∀ n α, α < (seq n).1 → (seq (n + 1)).1 ∈ C α := fun n =>
      (Classical.choose_spec (hstep (seq n).1 (seq n).2)).2.2
    let γ : Ordinal.{0} := ⨆ n : ℕ, (seq n).1
    have hγ_lt : γ < κ.ord := by
      apply iSup_lt_ord_of_lt_cof hκ _ (fun n => (seq n).1) (fun n => (seq n).2)
      simpa [Cardinal.mk_nat] using hunc
    have hγ_lim : Order.IsSuccLimit γ := isSuccLimit_iSup_nat (fun n => (seq n).1) hseq_mono
    have hbdd : BddAbove (Set.range fun n : ℕ => (seq n).1) := Ordinal.bddAbove_of_small
    have hseq_lt_γ : ∀ n, (seq n).1 < γ := fun n =>
      lt_of_lt_of_le (hseq_mono n) (le_ciSup hbdd (n + 1))
    refine ⟨γ, ⟨hγ_lt, ?_⟩, hseq_lt_γ 0⟩
    intro α hαγ
    apply (hC α (lt_trans hαγ hγ_lt)).2.2 γ hγ_lt hγ_lim
    intro η hηγ
    have hex : ∃ n : ℕ, max α η < (seq n).1 := by
      by_contra hall
      push Not at hall
      exact not_lt_of_ge (ciSup_le hall) (max_lt hαγ hηγ)
    rcases hex with ⟨n, hn⟩
    refine ⟨(seq (n + 1)).1, hseq_in n α (lt_of_le_of_lt (le_max_left _ _) hn),
      lt_trans (lt_of_le_of_lt (le_max_right _ _) hn) (hseq_mono n), hseq_lt_γ (n + 1)⟩
  · intro γ hγ hlim hunb
    refine ⟨hγ, fun α hαγ => ?_⟩
    apply (hC α (lt_trans hαγ hγ)).2.2 γ hγ hlim
    intro β hβγ
    rcases hunb (max α β) (max_lt hαγ hβγ) with ⟨δ, ⟨_, hδdiag⟩, hδgt, hδlt⟩
    exact ⟨δ, hδdiag α (lt_of_le_of_lt (le_max_left _ _) hδgt),
      lt_of_le_of_lt (le_max_right _ _) hδgt, hδlt⟩

private lemma isStationary_iff_not_mem_NS {δ : Ordinal.{0}} {S : Set Ordinal.{0}} :
    IsStationary δ S ↔ S ⊆ Set.Iio δ ∧ S ∉ NonStationaryIdeal δ := by
  constructor
  · rintro ⟨hsub, hstat⟩
    refine ⟨hsub, ?_⟩
    rintro ⟨_, C, hC, hdisj⟩
    rcases hstat C hC with ⟨x, hxS, hxC⟩
    exact Set.disjoint_left.mp hdisj hxS hxC
  · rintro ⟨hsub, hnot⟩
    refine ⟨hsub, fun C hC => ?_⟩
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hnot ⟨hsub, C, hC, Set.disjoint_iff_inter_eq_empty.mpr hemp⟩

private lemma ns_isKappaCompleteIdeal {κ : Cardinal.{0}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ) :
    IsKappaCompleteIdeal κ (NonStationaryIdeal κ.ord) := by
  refine ⟨fun _ h => h.1, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, C, hC, hdisj⟩
    rcases hC.2.1 0 (ord_isSuccLimit_of_regular hκ).bot_lt with ⟨γ, hγC, _⟩
    exact Set.disjoint_left.mp hdisj (hC.1 hγC) hγC
  · intro α hα
    refine ⟨Set.singleton_subset_iff.mpr hα, {γ | α < γ ∧ γ < κ.ord}, isClub_Ioo hκ hα, ?_⟩
    rw [Set.disjoint_singleton_left]
    intro h
    exact lt_irrefl α h.1
  · intro A B hAB ⟨hBsub, C, hC, hdisj⟩
    exact ⟨hAB.trans hBsub, C, hC, hdisj.mono_left hAB⟩
  · intro ι F hι hF
    choose C hC hdisj using fun i => (hF i).2
    refine ⟨Set.iUnion_subset fun i => (hF i).1,
      Set.Iio κ.ord ∩ ⋂ i, C i, isClub_iInter hκ hunc hι C hC, ?_⟩
    rw [Set.disjoint_left]
    intro x hxU hxC
    rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
    exact Set.disjoint_left.mp (hdisj i) hxi (Set.mem_iInter.mp hxC.2 i)

private lemma ns_isNormalIdeal {κ : Cardinal.{0}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ) :
    IsNormalIdeal κ (NonStationaryIdeal κ.ord) := by
  intro F hF
  let C : Ordinal.{0} → Set Ordinal.{0} := fun α =>
    if h : α < κ.ord then Classical.choose (hF α h).2 else Set.Iio κ.ord
  have hC : ∀ α < κ.ord, IsClub κ.ord (C α) := by
    intro α hα
    simp only [C, dif_pos hα]
    exact (Classical.choose_spec (hF α hα).2).1
  have hdisj : ∀ α < κ.ord, Disjoint (F α) (C α) := by
    intro α hα
    simp only [C, dif_pos hα]
    exact (Classical.choose_spec (hF α hα).2).2
  refine ⟨fun _ h => h.1, {γ | γ < κ.ord ∧ ∀ α < γ, γ ∈ C α},
    isClub_diagInter hκ hunc C hC, ?_⟩
  rw [Set.disjoint_left]
  rintro γ ⟨hγlt, α, hαγ, hγF⟩ ⟨_, hγdiag⟩
  exact Set.disjoint_left.mp (hdisj α (lt_trans hαγ hγlt)) hγF (hγdiag α hαγ)

private lemma fodor_pressing_down {κ : Cardinal.{0}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    (S : Set Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0})
    (hS : IsStationary κ.ord S) (hreg : ∀ γ ∈ S, f γ < γ) :
    ∃ α < κ.ord, IsStationary κ.ord {γ ∈ S | f γ = α} := by
  by_contra hnone
  push Not at hnone
  have hNS : ∀ α < κ.ord, {γ ∈ S | f γ = α} ∈ NonStationaryIdeal κ.ord := by
    intro α hα
    have hnot := hnone α hα
    rw [isStationary_iff_not_mem_NS] at hnot
    by_contra hnotmem
    exact hnot ⟨fun γ hγ => hS.1 hγ.1, hnotmem⟩
  have hdiag := ns_isNormalIdeal hκ hunc (fun α => {γ ∈ S | f γ = α}) hNS
  have hsub : S ⊆ {γ : Ordinal.{0} | γ < κ.ord ∧ ∃ α < γ, γ ∈ {γ' ∈ S | f γ' = α}} := by
    intro γ hγ
    exact ⟨hS.1 hγ, f γ, hreg γ hγ, hγ, rfl⟩
  have hS_NS := (ns_isKappaCompleteIdeal hκ hunc).2.2.2.1 S _ hsub hdiag
  exact (isStationary_iff_not_mem_NS.mp hS).2 hS_NS

/-! ### Part 2: Stationarity of cofinality strata `E^κ_ρ` via normal club enumeration -/

private lemma cofStratum_isStationary {κ ρ : Cardinal.{0}}
    (hκ : κ.IsRegular) (_hunc : ℵ₀ < κ) (hρ : ρ.IsRegular) (hρκ : ρ < κ) :
    IsStationary κ.ord (cofStratum κ ρ) := by
  refine ⟨fun _ h => h.1, fun C hC => ?_⟩
  -- Define a normal function `g : Ordinal.{0} → Ordinal.{0}` enumerating a closed subset of `C` below `κ.ord`
  let succStep : Ordinal.{0} → Ordinal.{0} := fun x =>
    if hx : x < κ.ord then Classical.choose (hC.2.1 x hx) else Order.succ x
  have hsucc_gt : ∀ x, x < succStep x := by
    intro x
    dsimp only [succStep]
    split_ifs with hx
    · exact (Classical.choose_spec (hC.2.1 x hx)).2
    · exact Order.lt_succ x
  have hsucc_in : ∀ x, x < κ.ord → succStep x ∈ C := by
    intro x hx
    dsimp only [succStep]
    rw [dif_pos hx]
    exact (Classical.choose_spec (hC.2.1 x hx)).1
  let g : Ordinal.{0} → Ordinal.{0} := fun α =>
    Ordinal.limitRecOn α
      (Classical.choose (hC.2.1 0 (ord_isSuccLimit_of_regular hκ).bot_lt))
      (fun _ prev => succStep prev)
      (fun β _ f => ⨆ η : Set.Iio β, f η.1 η.2)
  have hg_zero : g 0 = Classical.choose (hC.2.1 0 (ord_isSuccLimit_of_regular hκ).bot_lt) :=
    Ordinal.limitRecOn_zero _ _ _
  have hg_succ : ∀ α, g (α + 1) = succStep (g α) := fun α =>
    Ordinal.limitRecOn_add_one α _ _ _
  have hg_limit : ∀ β, Order.IsSuccLimit β → g β = ⨆ η : Set.Iio β, g η.1 := fun β hβ =>
    Ordinal.limitRecOn_limit β _ _ _ hβ
  have hg_strict : StrictMono g := by
    intro a b hab
    revert a
    refine Ordinal.limitRecOn b ?_ ?_ ?_
    · intro a ha; exact absurd ha not_lt_bot
    · intro c ih a ha
      rw [hg_succ]
      have ha' : a ≤ c := Order.le_of_lt_succ (by rwa [Order.succ_eq_add_one])
      rcases eq_or_lt_of_le ha' with rfl | hlt
      · exact hsucc_gt (g a)
      · exact lt_trans (ih hlt) (hsucc_gt (g c))
    · intro c hc ih a ha
      rw [hg_limit c hc]
      have hsucc_lt : a + 1 < c := by
        rw [← Order.succ_eq_add_one]; exact hc.succ_lt ha
      have hlt1 : g a < g (a + 1) := by rw [hg_succ]; exact hsucc_gt (g a)
      exact lt_of_lt_of_le hlt1 (le_ciSup (bddAbove_range_Iio c (fun x => g x.1)) ⟨a + 1, hsucc_lt⟩)
  have hg_isSuccLimit : ∀ β, Order.IsSuccLimit β → Order.IsSuccLimit (g β) := by
    intro β hβ
    have : Nonempty (Set.Iio β) := ⟨⟨0, hβ.bot_lt⟩⟩
    have h0lt : g 0 < g β := hg_strict hβ.bot_lt
    refine ⟨fun hmin => not_lt_of_ge (hmin (le_of_lt h0lt)) h0lt, ?_⟩
    intro δ hcov
    have hδ_lt : δ < ⨆ x : Set.Iio β, g x.1 := by rw [← hg_limit β hβ]; exact hcov.1
    have hex : ∃ x : Set.Iio β, δ < g x.1 := by
      by_contra hall
      push Not at hall
      exact not_lt_of_ge (ciSup_le hall) hδ_lt
    rcases hex with ⟨x, hx⟩
    exact hcov.2 hx (hg_strict x.2)
  have hg_in_C : ∀ α < κ.ord, g α ∈ C := by
    intro α
    refine Ordinal.limitRecOn α ?_ ?_ ?_
    · intro _
      rw [hg_zero]
      exact (Classical.choose_spec (hC.2.1 0 (ord_isSuccLimit_of_regular hκ).bot_lt)).1
    · intro β ih hβsucc
      have hβlt : β < κ.ord := lt_trans (by rw [← Order.succ_eq_add_one]; exact Order.lt_succ β) hβsucc
      rw [hg_succ]
      exact hsucc_in (g β) (hC.1 (ih hβlt))
    · intro β hβ ih hβlt
      have : Nonempty (Set.Iio β) := ⟨⟨0, hβ.bot_lt⟩⟩
      have hcard : β.card < κ := Cardinal.lt_ord.mp hβlt
      have hlt_κ : ∀ x : Set.Iio β, g x.1 < κ.ord := fun x => hC.1 (ih x.1 x.2 (lt_trans x.2 hβlt))
      have hgβ_eq : g β = ⨆ x : Set.Iio β, g x.1 := hg_limit β hβ
      have hgβ_lt : g β < κ.ord := by
        rw [hgβ_eq]
        exact iSup_Iio_lt_ord_of_lt_cof hκ hcard (fun x => g x.1) hlt_κ
      have hgβ_lim : Order.IsSuccLimit (g β) := hg_isSuccLimit β hβ
      apply hC.2.2 (g β) hgβ_lt hgβ_lim
      intro δ hδ
      rw [hgβ_eq] at hδ
      have hex : ∃ x : Set.Iio β, δ < g x.1 := by
        by_contra hall
        push Not at hall
        exact not_lt_of_ge (ciSup_le hall) hδ
      rcases hex with ⟨x, hx⟩
      exact ⟨g x.1, ih x.1 x.2 (lt_trans x.2 hβlt), hx, hg_strict x.2⟩
  have hρ_lt_κord : ρ.ord < κ.ord := Cardinal.ord_lt_ord.mpr hρκ
  have hρ_lim : Order.IsSuccLimit ρ.ord := ord_isSuccLimit_of_regular hρ
  have hgρ_in_C : g ρ.ord ∈ C := hg_in_C ρ.ord hρ_lt_κord
  have hgρ_cof : (g ρ.ord).cof = ρ := by
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      let e := equivShrink.{0} (Set.Iio ρ.ord)
      let f : Shrink.{0} (Set.Iio ρ.ord) → Ordinal.{0} := fun i => g (e.symm i).1
      have hlt_cof : Cardinal.lift.{0, 0} #(Shrink.{0} (Set.Iio ρ.ord)) <
          (Ordinal.lift.{0, 0} (g ρ.ord)).cof := by
        simpa [mk_shrink_Iio, Cardinal.card_ord] using hlt
      have hsup_lt : (⨆ i, f i) < g ρ.ord :=
        Ordinal.lift_iSup_lt_of_lt_cof hlt_cof (fun i => hg_strict (e.symm i).2)
      have hsup_eq : (⨆ i, f i) = g ρ.ord := by
        rw [hg_limit ρ.ord hρ_lim]
        exact Equiv.iSup_comp e.symm (g := fun x : Set.Iio ρ.ord => g x.1)
      rw [hsup_eq] at hsup_lt
      exact lt_irrefl _ hsup_lt
    · by_contra hlt
      push Not at hlt
      have : Nonempty (Set.Iio ρ.ord) := ⟨⟨0, hρ_lim.bot_lt⟩⟩
      rcases Ordinal.exists_lsub_cof (g ρ.ord) with ⟨ι, f, hlsub, hcard⟩
      have hfi_lt : ∀ i, f i < g ρ.ord := fun i => hlsub ▸ Ordinal.lt_lsub f i
      have hex : ∀ i : ι, ∃ x : Set.Iio ρ.ord, f i < g x.1 := by
        intro i
        have hlt_sup : f i < ⨆ x : Set.Iio ρ.ord, g x.1 := by
          rw [← hg_limit ρ.ord hρ_lim]
          exact hfi_lt i
        by_contra hall
        push Not at hall
        exact not_lt_of_ge (ciSup_le hall) hlt_sup
      choose idx hidx using hex
      have hsup_idx : (⨆ i : ι, (idx i).1) < ρ.ord :=
        iSup_lt_ord_of_lt_cof hρ (by rw [hcard]; exact hlt) (fun i => (idx i).1) (fun i => (idx i).2)
      let x₀ : Ordinal.{0} := ⨆ i : ι, (idx i).1
      have hbound : ∀ i : ι, f i < g x₀ := by
        intro i
        have hle : (idx i).1 ≤ x₀ := le_ciSup Ordinal.bddAbove_of_small i
        exact lt_of_lt_of_le (hidx i) (hg_strict.monotone hle)
      have hlsub_le : Ordinal.lsub f ≤ g x₀ := Ordinal.lsub_le_iff.mpr hbound
      rw [hlsub] at hlsub_le
      exact not_lt_of_ge hlsub_le (hg_strict hsup_idx)
  exact ⟨g ρ.ord, ⟨hC.1 hgρ_in_C, hgρ_cof⟩, hgρ_in_C⟩

/-! ### Part 3: Ulam's Matrix Splitting & Saturation Barrier on successor cardinals -/

private lemma card_lt_in_ideal {κ : Cardinal.{0}} {I : Set (Set Ordinal.{0})}
    (hI : IsKappaCompleteIdeal κ I) {A : Set Ordinal.{0}}
    (hAsub : A ⊆ Set.Iio κ.ord)
    (hAcard : haveI := small_of_subset_Iio hAsub; #(Shrink.{0} A) < κ) : A ∈ I := by
  haveI := small_of_subset_Iio hAsub
  let e := equivShrink.{0} A
  have hU : A = ⋃ i : Shrink.{0} A, ({(e.symm i).1} : Set Ordinal.{0}) := by
    ext y
    constructor
    · intro hy
      refine Set.mem_iUnion.mpr ⟨e ⟨y, hy⟩, ?_⟩
      simp
    · intro hy
      rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
      rw [Set.mem_singleton_iff] at hi
      rw [hi]
      exact (e.symm i).2
  rw [hU]
  exact hI.2.2.2.2 (fun i : Shrink.{0} A => {(e.symm i).1}) hAcard
    (fun i => hI.2.2.1 (e.symm i).1 (hAsub (e.symm i).2))

private lemma ulam_splitting {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ)
    (I : Set (Set Ordinal.{0})) (hI : IsKappaCompleteIdeal (Order.succ μ) I)
    (S : Set Ordinal.{0}) (hSsub : S ⊆ Set.Iio (Order.succ μ).ord) (hSpos : S ∉ I) :
    ∃ (ι : Type) (A : ι → Set Ordinal.{0}),
      #ι = Order.succ μ ∧
      (∀ i, A i ⊆ S ∧ A i ∉ I) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) := by
  let κ := Order.succ μ
  have hμ_lt_κ : μ < κ := Order.lt_succ μ
  have := Ordinal.small_Iio μ.ord
  have := Ordinal.small_Iio κ.ord
  let Tμ : Type := Shrink.{0} (Set.Iio μ.ord)
  let Tκ : Type := Shrink.{0} (Set.Iio κ.ord)
  let eκ : Set.Iio κ.ord ≃ Tκ := equivShrink.{0} (Set.Iio κ.ord)
  have hTμ_card : #Tμ = μ := by
    have h := mk_shrink_Iio μ.ord
    simpa [Tμ, Cardinal.card_ord] using h
  have hTκ_card : #Tκ = κ := by
    have h := mk_shrink_Iio κ.ord
    simpa [Tκ, Cardinal.card_ord] using h
  -- For every α < κ.ord, `#(Shrink (Set.Iio α)) = α.card ≤ μ = #Tμ`, so choose an injection `emb α`.
  have hex_emb : ∀ α : Ordinal.{0}, α < κ.ord → Nonempty (Set.Iio α ↪ Tμ) := by
    intro α hα
    have := Ordinal.small_Iio α
    have hle : #(Shrink.{0} (Set.Iio α)) ≤ #Tμ := by
      rw [mk_shrink_Iio, hTμ_card]
      exact Order.le_of_lt_succ (Cardinal.lt_ord.mp hα)
    rcases hle with ⟨f⟩
    exact ⟨(equivShrink.{0} (Set.Iio α)).toEmbedding.trans f⟩
  let emb : (α : Ordinal.{0}) → α < κ.ord → (Set.Iio α ↪ Tμ) :=
    fun α hα => Classical.choice (hex_emb α hα)
  -- Ulam matrix indexed by `ξ : Tμ` and `b : Tκ`
  let M : Tμ → Tκ → Set Ordinal.{0} := fun ξ b =>
    {α : Ordinal.{0} | ∃ (hα : α < κ.ord) (hβα : (eκ.symm b).1 < α),
      emb α hα ⟨(eκ.symm b).1, hβα⟩ = ξ}
  -- Row disjointness
  have hrow_disj : ∀ (ξ : Tμ) (b₁ b₂ : Tκ), b₁ ≠ b₂ → Disjoint (M ξ b₁) (M ξ b₂) := by
    intro ξ b₁ b₂ hne
    rw [Set.disjoint_left]
    rintro α ⟨hα, h1, he1⟩ ⟨_, h2, he2⟩
    have hinj := (emb α hα).injective (he1.trans he2.symm)
    have hval : (eκ.symm b₁).1 = (eκ.symm b₂).1 := congrArg (fun x : Set.Iio α => x.1) hinj
    exact hne (eκ.symm.injective (Subtype.ext hval))
  -- Column exhaustion
  have hcol_pos : ∀ b : Tκ, ∃ ξ : Tμ, S ∩ M ξ b ∉ I := by
    intro b
    by_contra hall
    push Not at hall
    have hU_in : (⋃ ξ : Tμ, S ∩ M ξ b) ∈ I :=
      hI.2.2.2.2 (fun ξ : Tμ => S ∩ M ξ b) (by rw [hTμ_card]; exact hμ_lt_κ) hall
    let β : Set.Iio κ.ord := eκ.symm b
    let R : Set Ordinal.{0} := S \ (⋃ ξ : Tμ, S ∩ M ξ b)
    have hRsub_S : R ⊆ S := Set.sdiff_subset
    have hrem_sub : R ⊆ Set.Iio (Order.succ β.1) := by
      intro α ⟨hαS, hnotU⟩
      by_contra hge
      have hβα : β.1 < α := by
        have hle : Order.succ β.1 ≤ α := le_of_not_gt hge
        exact lt_of_lt_of_le (Order.lt_succ β.1) hle
      have hαlt : α < κ.ord := hSsub hαS
      let ξ : Tμ := emb α hαlt ⟨β.1, hβα⟩
      exact hnotU (Set.mem_iUnion.mpr ⟨ξ, hαS, hαlt, hβα, rfl⟩)
    have hκ_reg : κ.IsRegular := Cardinal.isRegular_succ hμ
    have hsucc_lt : Order.succ β.1 < κ.ord := succ_lt_ord_of_regular hκ_reg β.2
    have hrem_card :
        have := small_of_subset_Iio (hRsub_S.trans hSsub)
        #(Shrink.{0} R) < κ := by
      have := small_of_subset_Iio (hRsub_S.trans hSsub)
      have hle_lift :
          Cardinal.lift.{1, 0} #(Shrink.{0} R) ≤
            Cardinal.lift.{1, 0} #(Shrink.{0} (Set.Iio (Order.succ β.1))) := by
        rw [lift_mk_shrink_zero, lift_mk_shrink_zero]
        exact Cardinal.mk_le_mk_of_subset hrem_sub
      have hle : #(Shrink.{0} R) ≤ (Order.succ β.1).card := by
        have := Cardinal.lift_le.mp hle_lift
        rwa [mk_shrink_Iio] at this
      exact lt_of_le_of_lt hle (Cardinal.lt_ord.mp hsucc_lt)
    have hrem_in : R ∈ I :=
      card_lt_in_ideal hI (hRsub_S.trans hSsub) hrem_card
    have hS_union : S ⊆ R ∪ (⋃ ξ : Tμ, S ∩ M ξ b) := by
      intro x hx
      by_cases h : x ∈ ⋃ ξ : Tμ, S ∩ M ξ b
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
    have htwo_lt : #(Fin 2) < κ := by
      simp only [Cardinal.mk_fintype, Fintype.card_fin]
      exact lt_trans (lt_of_lt_of_le (Cardinal.natCast_lt_aleph0 (n := 2)) hμ) hμ_lt_κ
    have hpair_in : R ∪ (⋃ ξ : Tμ, S ∩ M ξ b) ∈ I := by
      have hEq : R ∪ (⋃ ξ : Tμ, S ∩ M ξ b) =
          ⋃ i : Fin 2, if i = 0 then R else (⋃ ξ : Tμ, S ∩ M ξ b) := by
        ext x
        simp [Fin.exists_fin_two]
      rw [hEq]
      apply hI.2.2.2.2 _ htwo_lt
      intro i; fin_cases i <;> assumption
    exact hSpos (hI.2.2.2.1 S _ hS_union hpair_in)
  choose row hrow using hcol_pos
  -- Pigeonhole entirely in `Type 0`!
  have hex_row : ∃ ξ₀ : Tμ, #{b : Tκ | row b = ξ₀} = κ := by
    by_contra hnone
    push Not at hnone
    have hle_μ : ∀ ξ : Tμ, #{b : Tκ | row b = ξ} ≤ μ := by
      intro ξ
      have hle_κ : #{b : Tκ | row b = ξ} ≤ κ := by
        have h1 : #{b : Tκ | row b = ξ} ≤ #Tκ := Cardinal.mk_subtype_le _
        rwa [hTκ_card] at h1
      exact Order.le_of_lt_succ (lt_of_le_of_ne hle_κ (hnone ξ))
    have hcov : (Set.univ : Set Tκ) = ⋃ ξ : Tμ, {b : Tκ | row b = ξ} := by
      ext b; simp
    have hcard_univ : #Tκ ≤ μ * μ := by
      calc #Tκ
          = #(Set.univ : Set Tκ) := (Cardinal.mk_univ).symm
        _ = #(⋃ ξ : Tμ, {b : Tκ | row b = ξ}) := by rw [hcov]
        _ ≤ Cardinal.sum (fun ξ : Tμ => #{b : Tκ | row b = ξ}) :=
            Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : Tμ => μ) := Cardinal.sum_le_sum _ _ hle_μ
        _ = #Tμ * μ := by simpa using Cardinal.sum_const Tμ μ
        _ = μ * μ := by rw [hTμ_card]
    rw [hTκ_card, Cardinal.mul_eq_self hμ] at hcard_univ
    exact not_lt_of_ge hcard_univ hμ_lt_κ
  rcases hex_row with ⟨ξ₀, hξ₀_card⟩
  refine ⟨{b : Tκ // row b = ξ₀}, fun b => S ∩ M ξ₀ b.1, hξ₀_card, ?_, ?_⟩
  · intro b
    refine ⟨Set.inter_subset_left, ?_⟩
    dsimp only
    have hb := hrow b.1
    rwa [b.2] at hb
  · intro b₁ b₂ hne
    have hne' : b₁.1 ≠ b₂.1 := fun h => hne (Subtype.ext h)
    exact (hrow_disj ξ₀ b₁.1 b₂.1 hne').mono Set.inter_subset_right Set.inter_subset_right

private lemma not_saturated_of_ulam {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ)
    (I : Set (Set Ordinal.{0})) (hI : IsKappaCompleteIdeal (Order.succ μ) I) :
    ¬ IsSaturatedIdeal (Order.succ μ) (Order.succ μ) I := by
  intro hsat
  rcases ulam_splitting hμ I hI (Set.Iio (Order.succ μ).ord) Set.Subset.rfl hI.2.1 with
    ⟨ι, A, hcard, hpos, hdisj⟩
  apply hsat
  refine ⟨ι, A, hcard, hpos, fun i j hij => ?_⟩
  have hemp : A i ∩ A j = ∅ := Set.disjoint_iff_inter_eq_empty.mp (hdisj i j hij)
  rw [hemp]
  have hκ_reg : (Order.succ μ).IsRegular := Cardinal.isRegular_succ hμ
  exact hI.2.2.2.1 ∅ {0} (Set.empty_subset _) (hI.2.2.1 0 (ord_isSuccLimit_of_regular hκ_reg).bot_lt)

/-! ### Part 4: Restriction of ideals and `NS_{ω₂} ↾ cof(ω₁)` -/

private lemma restrictIdeal_isKappaComplete {κ : Cardinal.{0}} {I : Set (Set Ordinal.{0})}
    (hI : IsKappaCompleteIdeal κ I) {S : Set Ordinal.{0}}
    (hSsub : S ⊆ Set.Iio κ.ord) (hSpos : S ∉ I) :
    IsKappaCompleteIdeal κ (restrictIdeal κ.ord I S) := by
  refine ⟨fun _ h => h.1, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, hmem⟩
    rw [Set.inter_eq_right.mpr hSsub] at hmem
    exact hSpos hmem
  · intro α hα
    exact ⟨Set.singleton_subset_iff.mpr hα,
      hI.2.2.2.1 _ _ Set.inter_subset_left (hI.2.2.1 α hα)⟩
  · intro A B hAB ⟨hBsub, hBS⟩
    exact ⟨hAB.trans hBsub, hI.2.2.2.1 _ _ (Set.inter_subset_inter_left S hAB) hBS⟩
  · intro ι F hι hF
    refine ⟨Set.iUnion_subset fun i => (hF i).1, ?_⟩
    rw [Set.iUnion_inter]
    exact hI.2.2.2.2 (fun i => F i ∩ S) hι (fun i => (hF i).2)

private lemma restrictIdeal_isNormal {κ : Cardinal.{0}} {I : Set (Set Ordinal.{0})}
    (hI : IsKappaCompleteIdeal κ I) (hN : IsNormalIdeal κ I)
    {S : Set Ordinal.{0}} :
    IsNormalIdeal κ (restrictIdeal κ.ord I S) := by
  intro F hF
  refine ⟨fun _ h => h.1, ?_⟩
  have hdiag := hN (fun α => F α ∩ S) (fun α hα => (hF α hα).2)
  have hsub : {γ : Ordinal.{0} | γ < κ.ord ∧ ∃ α < γ, γ ∈ F α} ∩ S ⊆
      {γ : Ordinal.{0} | γ < κ.ord ∧ ∃ α < γ, γ ∈ F α ∩ S} := by
    rintro γ ⟨⟨hγlt, α, hαγ, hγF⟩, hγS⟩
    exact ⟨hγlt, α, hαγ, hγF, hγS⟩
  exact hI.2.2.2.1 _ _ hsub hdiag

private lemma restrictIdeal_saturated_mono {κ θ : Cardinal.{0}} {I : Set (Set Ordinal.{0})}
    {S : Set Ordinal.{0}} (_hI : IsKappaCompleteIdeal κ I)
    (_hSsub : S ⊆ Set.Iio κ.ord) (_hSpos : S ∉ I)
    (hsat : IsSaturatedIdeal κ θ I) :
    IsSaturatedIdeal κ θ (restrictIdeal κ.ord I S) := by
  intro hnot
  rcases hnot with ⟨ι, A, hcard, hpos, hinter⟩
  apply hsat
  refine ⟨ι, fun i => A i ∩ S, hcard, ?_, ?_⟩
  · intro i
    refine ⟨Set.inter_subset_left.trans (hpos i).1, ?_⟩
    intro hmem
    exact (hpos i).2 ⟨(hpos i).1, hmem⟩
  · intro i j hij
    have hmem := (hinter i j hij).2
    have hEq : (A i ∩ S) ∩ (A j ∩ S) = (A i ∩ A j) ∩ S := by
      ext x; simp [and_assoc, and_left_comm, and_comm]
    rw [hEq]
    exact hmem

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_498667.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro κ hκ hunc
    exact ⟨ns_isKappaCompleteIdeal hκ hunc, ns_isNormalIdeal hκ hunc,
      fodor_pressing_down hκ hunc⟩
  · intro κ ρ hκ hunc hρ hρκ
    exact cofStratum_isStationary hκ hunc hρ hρκ
  · intro μ hμ
    dsimp only
    intro I hI
    exact ⟨ulam_splitting hμ I hI, not_saturated_of_ulam hμ I hI⟩
  · dsimp only
    set c₀ := Cardinal.aleph 0
    set c₁ := Cardinal.aleph 1
    set c₂ := Cardinal.aleph 2
    set S₂₁ := cofStratum c₂ c₁
    set S₂₀ := cofStratum c₂ c₀
    set I₂ := NonStationaryIdeal c₂.ord
    set I₂₁ := restrictIdeal c₂.ord I₂ S₂₁
    have hc₀_eq : c₀ = ℵ₀ := Cardinal.aleph_zero
    have hc₁_eq : c₁ = Order.succ c₀ := by
      simp only [c₁, c₀]
      simpa using (Cardinal.succ_aleph 0).symm
    have hc₂_eq : c₂ = Order.succ c₁ := by
      simp only [c₂, c₁]
      simpa [one_add_one_eq_two] using (Cardinal.succ_aleph 1).symm
    have hc₀_reg : c₀.IsRegular := by rw [hc₀_eq]; exact Cardinal.isRegular_aleph0
    have hc₁_reg : c₁.IsRegular := by
      rw [hc₁_eq]; exact Cardinal.isRegular_succ (by rw [hc₀_eq])
    have hc₂_reg : c₂.IsRegular := by
      rw [hc₂_eq]
      exact Cardinal.isRegular_succ (le_of_lt (by rw [hc₁_eq, hc₀_eq]; exact Order.lt_succ ℵ₀))
    have h01 : c₀ < c₁ := by rw [hc₁_eq]; exact Order.lt_succ c₀
    have h12 : c₁ < c₂ := by rw [hc₂_eq]; exact Order.lt_succ c₁
    have h02 : c₀ < c₂ := lt_trans h01 h12
    have hunc₂ : ℵ₀ < c₂ := by rwa [← hc₀_eq]
    have hI₂ : IsKappaCompleteIdeal c₂ I₂ := ns_isKappaCompleteIdeal hc₂_reg hunc₂
    have hN₂ : IsNormalIdeal c₂ I₂ := ns_isNormalIdeal hc₂_reg hunc₂
    have hS₂₁_stat : IsStationary c₂.ord S₂₁ := cofStratum_isStationary hc₂_reg hunc₂ hc₁_reg h12
    have hS₂₀_stat : IsStationary c₂.ord S₂₀ := cofStratum_isStationary hc₂_reg hunc₂ hc₀_reg h02
    have hS₂₁_pos : S₂₁ ∉ I₂ := (isStationary_iff_not_mem_NS.mp hS₂₁_stat).2
    have hS₂₀_pos : S₂₀ ∉ I₂ := (isStationary_iff_not_mem_NS.mp hS₂₀_stat).2
    have hI₂₁ : IsKappaCompleteIdeal c₂ I₂₁ :=
      restrictIdeal_isKappaComplete hI₂ hS₂₁_stat.1 hS₂₁_pos
    have hN₂₁ : IsNormalIdeal c₂ I₂₁ := restrictIdeal_isNormal hI₂ hN₂
    have hstrict : I₂ ⊂ I₂₁ := by
      refine ⟨fun A hA => ⟨hA.1, hI₂.2.2.2.1 _ _ Set.inter_subset_left hA⟩, ?_⟩
      intro hsub
      have hS₂₀_in : S₂₀ ∈ I₂₁ := by
        refine ⟨hS₂₀_stat.1, ?_⟩
        have hemp : S₂₀ ∩ S₂₁ = ∅ := by
          ext α
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, h0⟩, ⟨_, h1⟩⟩
          exact ne_of_lt h01 (h0.symm.trans h1)
        rw [hemp]
        exact hI₂.2.2.2.1 ∅ {0} (Set.empty_subset _)
          (hI₂.2.2.1 0 (ord_isSuccLimit_of_regular hc₂_reg).bot_lt)
      exact hS₂₀_pos (hsub hS₂₀_in)
    have hc₁_inf : ℵ₀ ≤ c₁ := le_of_lt (by rwa [← hc₀_eq])
    refine ⟨hI₂₁, hN₂₁, hstrict, ?_, ?_, ?_, ?_⟩
    · have hsplit := ulam_splitting hc₁_inf I₂ (by rwa [← hc₂_eq]) S₂₁
        (by rw [← hc₂_eq]; exact hS₂₁_stat.1) hS₂₁_pos
      rcases hsplit with ⟨ι, A, hcard, hpos, hdisj⟩
      refine ⟨ι, A, by rwa [← hc₂_eq] at hcard, fun i => ?_, hdisj⟩
      exact ⟨(hpos i).1, isStationary_iff_not_mem_NS.mpr
        ⟨(hpos i).1.trans hS₂₁_stat.1, (hpos i).2⟩⟩
    · have hnsat := not_saturated_of_ulam hc₁_inf I₂ (by rwa [← hc₂_eq])
      rwa [← hc₂_eq] at hnsat
    · have hnsat := not_saturated_of_ulam hc₁_inf I₂₁ (by rwa [← hc₂_eq])
      rwa [← hc₂_eq] at hnsat
    · intro κ θ I S hI hSsub hSpos hsat
      exact restrictIdeal_saturated_mono hI hSsub hSpos hsat
