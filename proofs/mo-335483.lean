import OMAStatements.S_mo_335483
import Mathlib

namespace OMA_Helpers
open Cardinal Set OMA.S_mo_335483

lemma small_mono {lam : Cardinal.{0}} {A B : Set Ordinal.{0}} (h : A ⊆ B) (hB : Small lam B) :
    Small lam A := (Cardinal.mk_le_mk_of_subset h).trans_lt hB

lemma reg {lam : Cardinal.{0}} (hl : ℵ₀ ≤ lam) : lam.ord.cof.IsRegular :=
  Cardinal.isRegular_cof (Cardinal.isSuccLimit_ord hl)

lemma bdd {lam : Cardinal.{0}} {α : Ordinal.{0}} (hα : α.cof = lam.ord.cof)
    {A : Set Ordinal.{0}} (hA : Small lam A) (h : ∀ x ∈ A, x < α) :
    ∃ b < α, ∀ x ∈ A, x < b := by
  have h1 : #A < (Ordinal.lift.{1} α).cof := by
    rw [← Ordinal.lift_cof, hα]; exact hA
  refine ⟨_, Ordinal.sSup_add_one_lt_of_lt_cof h1 h, fun x hx => ?_⟩
  have h2 : BddAbove ((· + 1) '' A) := by
    refine ⟨α, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact Order.add_one_le_of_lt (h y hy)
  exact (Order.lt_add_one_iff.2 le_rfl).trans_le (le_csSup h2 ⟨x, hx, rfl⟩)

lemma small_union {lam : Cardinal.{0}} (hl : ℵ₀ ≤ lam) {A B : Set Ordinal.{0}}
    (hA : Small lam A) (hB : Small lam B) : Small lam (A ∪ B) :=
  (Cardinal.mk_union_le A B).trans_lt
    (Cardinal.add_lt_of_lt (reg hl).lift.aleph0_le hA hB)

lemma small_iUnion {lam : Cardinal.{0}} (hl : ℵ₀ ≤ lam) {Θ : Type} (hΘ : #Θ < lam.ord.cof)
    {A : Θ → Set Ordinal.{0}} (hA : ∀ i, Small lam (A i)) : Small lam (⋃ i, A i) := by
  have h1 : (⋃ i, A i) = ⋃ i : ULift.{1} Θ, A i.down := by
    ext x; simp
  rw [h1]
  refine (Cardinal.mk_iUnion_le_sum_mk).trans_lt ?_
  refine Cardinal.sum_lt_lift_of_isRegular.{1, 1} (reg hl).lift ?_ (fun i => hA i.down)
  rw [Cardinal.mk_uLift, Cardinal.lift_lift]
  exact Cardinal.lift_lt.2 hΘ

lemma exists_ladder {lam : Cardinal.{0}} {S : Set Ordinal.{0}} (hS : S ⊆ CofSet lam) :
    ∃ c, LadderSystem lam S c := by
  have key : ∀ α : Ordinal.{0}, ∃ C : Set Ordinal.{0}, α ∈ S →
      C ⊆ Iio α ∧ (∀ β < α, ∃ γ ∈ C, β ≤ γ) ∧ ∀ β < α, Small lam (C ∩ Iio β) := by
    intro α
    by_cases hα : α ∈ S
    swap
    · exact ⟨∅, fun h => absurd h hα⟩
    have hc := (hS hα).2
    obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := α) (a := lam.ord.cof.ord) (by rw [hc])
    have hcof : ∀ β < α, ∃ j, β ≤ (f j).1 := by
      intro β hβ
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hf.isCofinal_range ⟨β, hβ⟩
      exact ⟨j, hj⟩
    refine ⟨range fun i => (f i).1, fun _ => ⟨?_, ?_, ?_⟩⟩
    · rintro _ ⟨i, rfl⟩; exact (f i).2
    · intro β hβ
      obtain ⟨j, hj⟩ := hcof β hβ
      exact ⟨_, ⟨j, rfl⟩, hj⟩
    · intro β hβ
      obtain ⟨j, hj⟩ := hcof β hβ
      have hsub : (range fun i => (f i).1) ∩ Iio β ⊆
          range fun i : Iio j.1 => (f ⟨i.1, lt_trans (mem_Iio.1 i.2) (mem_Iio.1 j.2)⟩).1 := by
        rintro _ ⟨⟨i, rfl⟩, hi⟩
        have : i < j := hf.strictMono.lt_iff_lt.1
          (show (f i).1 < (f j).1 from lt_of_lt_of_le (mem_Iio.1 hi) hj)
        exact ⟨⟨i.1, this⟩, rfl⟩
      refine small_mono hsub ?_
      refine Cardinal.mk_range_le.trans_lt ?_
      rw [Cardinal.mk_Iio_ordinal]
      exact Cardinal.lift_lt.2 (Cardinal.lt_ord.1 j.2)
  choose c hc using key
  exact ⟨c, fun α hα => hc α hα⟩

lemma not_small {lam : Cardinal.{0}} {S : Set Ordinal.{0}} (hS : S ⊆ CofSet lam)
    {c} (hc : LadderSystem lam S c) {α} (hα : α ∈ S) : ¬ Small lam (c α) := by
  intro h
  obtain ⟨b, hb, h1⟩ := bdd (hS hα).2 h (fun x hx => (hc α hα).1 hx)
  obtain ⟨γ, hγ, h2⟩ := (hc α hα).2.1 b hb
  exact absurd (h1 γ hγ) (not_lt.2 h2)

lemma stat_mono {δ : Ordinal.{0}} {A B : Set Ordinal.{0}} (h : A ⊆ B) (hA : StatIn δ A) :
    StatIn δ B := fun C hC => by
  obtain ⟨α, h1, h2⟩ := hA C hC
  exact ⟨α, h h1, h2⟩

lemma part1 {lam : Cardinal.{0}} (hl : ℵ₀ ≤ lam) {S : Set Ordinal.{0}} (hS : S ⊆ CofSet lam)
    (hW : WeakDiamond lam S) {c} (hc : LadderSystem lam S c) :
    ∃ g : Ordinal.{0} → Bool, ∀ F : Ordinal.{0} → Bool,
        StatIn (Order.succ lam).ord {α ∈ S | ¬ Small lam {β ∈ c α | F β ≠ g α}} := by
  classical
  obtain ⟨g, hg⟩ := hW (fun α h => decide (α ∈ S ∧ Small lam {β ∈ c α | h β ≠ true})) (by
    intro α h h' hh
    by_cases hα : α ∈ S
    · have : {β ∈ c α | h β ≠ true} = {β ∈ c α | h' β ≠ true} := by
        ext β
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, by rwa [← hh β ((hc α hα).1 h1)]⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, by rwa [hh β ((hc α hα).1 h1)]⟩
      simp only [this]
    · simp [hα])
  refine ⟨fun α => !(g α), fun F => stat_mono ?_ (hg F)⟩
  rintro α ⟨hα, h⟩
  refine ⟨hα, fun hs => ?_⟩
  change Small lam {β ∈ c α | F β ≠ !(g α)} at hs
  cases hgα : g α
  · rw [hgα] at h hs
    simp only [decide_eq_false_iff_not] at h
    exact h ⟨hα, hs⟩
  · rw [hgα] at h hs
    simp only [decide_eq_true_eq] at h
    refine not_small hS hc hα (small_mono ?_ (small_union hl h.2 hs))
    intro β hβ
    cases hF : F β
    · exact Or.inl ⟨hβ, by simp [hF]⟩
    · exact Or.inr ⟨hβ, by simp [hF]⟩

lemma part2 {lam : Cardinal.{0}} {S : Set Ordinal.{0}} (hD : Diamond lam S) :
    WeakDiamond lam S := by
  obtain ⟨h, hh⟩ := hD
  intro P hP
  exact ⟨fun α => P α (h α), fun F => stat_mono (fun α hα => ⟨hα.1, hP _ _ _ hα.2⟩) (hh F)⟩

lemma part3 {lam : Cardinal.{0}} (hl : ℵ₀ ≤ lam) {S : Set Ordinal.{0}} (hS : S ⊆ CofSet lam)
    (hu : ∀ c, LadderSystem lam S c → ConstUnif Bool lam S c) : ¬ WeakDiamond lam S := by
  intro hW
  obtain ⟨c, hc⟩ := exists_ladder hS
  obtain ⟨g, hg⟩ := part1 hl hS hW hc
  obtain ⟨F, hF⟩ := hu c hc g
  obtain ⟨α, h1, -⟩ := hg F (Iio (Order.succ lam).ord)
    ⟨subset_rfl, fun β hβ => ⟨β, hβ, le_rfl⟩, fun ε hε _ _ => hε⟩
  exact h1.2 (hF α h1.1)

lemma part5 {lam : Cardinal.{0}} {S : Set Ordinal.{0}} (hS : S ⊆ CofSet lam) (hl : ℵ₀ ≤ lam)
    (hN : NonReflecting lam S) {c} (hc : LadderSystem lam S c) (δ : Ordinal.{0}) :
    δ < (Order.succ lam).ord →
    ∃ d : Ordinal.{0} → Ordinal.{0}, (∀ α ∈ S, α < δ → d α < α) ∧
        ∀ α ∈ S, ∀ β ∈ S, α < δ → β < δ → α < β →
          Disjoint (c α \ Iio (d α)) (c β \ Iio (d β)) := by
  have hpos : ∀ α ∈ S, 0 < α := by
    intro α hα
    rw [← Ordinal.cof_pos, (hS hα).2]
    exact (reg hl).pos
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
  intro hδ
  rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl | ⟨γ, rfl⟩ | hlim
  · exact ⟨fun _ => 0, fun α _ h => absurd h not_lt_bot,
      fun α _ β _ h => absurd h not_lt_bot⟩
  · have hγ : γ < Order.succ γ := Order.lt_succ γ
    obtain ⟨d, h1, h2⟩ := ih γ hγ (hγ.trans hδ)
    by_cases hγS : γ ∈ S
    swap
    · have hlt : ∀ α ∈ S, α < Order.succ γ → α < γ := fun α hα h =>
        lt_of_le_of_ne (Order.lt_succ_iff.1 h) (by rintro rfl; exact hγS hα)
      exact ⟨d, fun α hα h => h1 α hα (hlt α hα h),
        fun α hα β hβ h h' => h2 α hα β hβ (hlt α hα h) (hlt β hβ h')⟩
    have key : ∀ α, ∃ b, α ∈ S → α < γ → b < α ∧ ∀ x ∈ c γ ∩ Iio α, x < b := by
      intro α
      by_cases h : α ∈ S ∧ α < γ
      · obtain ⟨b, hb, hb'⟩ := bdd (hS h.1).2 ((hc γ hγS).2.2 α h.2) (fun x hx => hx.2)
        exact ⟨b, fun _ _ => ⟨hb, hb'⟩⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose b hb using key
    refine ⟨fun α => if α < γ then max (d α) (b α) else 0, ?_, ?_⟩
    · intro α hα h
      by_cases hαγ : α < γ
      · simp only [hαγ, if_true]
        exact max_lt (h1 α hα hαγ) (hb α hα hαγ).1
      · simp only [hαγ, if_false]
        exact hpos α hα
    · intro α hα β hβ _ h' hαβ
      have hαγ : α < γ := hαβ.trans_le (Order.lt_succ_iff.1 h')
      simp only [hαγ, if_true]
      rw [Set.disjoint_left]
      rintro x ⟨hx, hx1⟩ ⟨hy, hy1⟩
      simp only [mem_Iio, not_lt, max_le_iff] at hx1 hy1
      by_cases hβγ : β < γ
      · simp only [hβγ, if_true, max_le_iff] at hy1
        exact Set.disjoint_left.1 (h2 α hα β hβ hαγ hβγ hαβ)
          ⟨hx, by simpa using hx1.1⟩ ⟨hy, by simpa using hy1.1⟩
      · obtain rfl : β = γ := le_antisymm (Order.lt_succ_iff.1 h') (not_lt.1 hβγ)
        exact absurd ((hb α hα hαγ).2 x ⟨hy, (hc α hα).1 hx⟩) (not_lt.2 hx1.2)
  · obtain ⟨C, ⟨hC1, hC2, hC3⟩, hCS⟩ := hN δ hδ hlim
    have hnot : ∀ α ∈ S, α ∉ C := fun α hα h => Set.disjoint_left.1 hCS h hα
    have key : ∀ α, ∃ b, α ∈ S → α < δ → b < α ∧ ∀ x ∈ C, x < α → x ≤ b := by
      intro α
      by_cases h : α ∈ S ∧ α < δ
      · have h3 : ¬ ∀ β < α, ∃ γ ∈ C, β < γ ∧ γ < α := fun h4 =>
          hnot α h.1 (hC3 α h.2 (hpos α h.1).ne' h4)
        push Not at h3
        obtain ⟨b, hb, hb'⟩ := h3
        exact ⟨b, fun _ _ => ⟨hb, fun x hx hxα => not_lt.1 fun hbx =>
          absurd hxα (not_lt.2 (hb' x hx hbx))⟩⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose b hb using key
    have key2 : ∀ ε, ∃ d : Ordinal.{0} → Ordinal.{0}, ε < δ →
        (∀ α ∈ S, α < ε → d α < α) ∧
        ∀ α ∈ S, ∀ β ∈ S, α < ε → β < ε → α < β →
          Disjoint (c α \ Iio (d α)) (c β \ Iio (d β)) := by
      intro ε
      by_cases h : ε < δ
      · obtain ⟨d, hd⟩ := ih ε h (h.trans hδ)
        exact ⟨d, fun _ => hd⟩
      · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
    choose d hd using key2
    let e : Ordinal.{0} → Ordinal.{0} := fun α => sInf {γ | γ ∈ C ∧ α ≤ γ}
    have he : ∀ α ∈ S, α < δ → e α ∈ C ∧ α < e α := by
      intro α hα h
      obtain ⟨γ, h1, h2⟩ := hC2 α h
      have h3 : e α ∈ {γ | γ ∈ C ∧ α ≤ γ} := csInf_mem ⟨γ, h1, h2⟩
      exact ⟨h3.1, lt_of_le_of_ne h3.2 (fun h4 => hnot α hα (h4.symm ▸ h3.1))⟩
    refine ⟨fun α => max (d (e α) α) (b α), ?_, ?_⟩
    · intro α hα h
      exact max_lt ((hd _ (hC1 (he α hα h).1)).1 α hα (he α hα h).2) (hb α hα h).1
    · intro α hα β hβ h h' hαβ
      rw [Set.disjoint_left]
      rintro x ⟨hx, hx1⟩ ⟨hy, hy1⟩
      simp only [mem_Iio, not_lt, max_le_iff] at hx1 hy1
      obtain ⟨a1, a2⟩ := he α hα h
      obtain ⟨b1, b2⟩ := he β hβ h'
      by_cases hlt : e α < β
      · have h5 := (hb β hβ h').2 _ a1 hlt
        have h6 : x < α := (hc α hα).1 hx
        exact absurd (h6.trans (a2.trans_le (h5.trans hy1.2))) (lt_irrefl _)
      · have h5 : e β ≤ e α := csInf_le' ⟨a1, not_lt.1 hlt⟩
        have h6 : e α ≤ e β := csInf_le' ⟨b1, hαβ.le.trans b2.le⟩
        have h7 := le_antisymm h5 h6
        rw [h7] at hy1 b2
        exact Set.disjoint_left.1 ((hd _ (hC1 a1)).2 α hα β hβ a2 b2 hαβ)
          ⟨hx, by simpa using hx1.1⟩ ⟨hy, by simpa using hy1.1⟩

end OMA_Helpers

open Cardinal Set OMA.S_mo_335483 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_335483.main := by
  intro lam hl S hS
  refine ⟨fun hW c hc => part1 hl hS hW hc, part2, fun _ => ⟨exists_ladder hS, fun hu =>
    ⟨part3 hl hS hu, fun hD => part3 hl hS hu (part2 hD)⟩⟩, ?_, ?_⟩
  · intro c hc hu Θ hΘ g
    choose F hF using fun θ : Θ => hu (fun α => g α θ)
    refine ⟨fun β θ => F θ β, fun α hα => small_mono ?_
      (small_iUnion hl hΘ (fun θ => hF θ α hα))⟩
    rintro β ⟨h1, h2⟩
    obtain ⟨θ, hθ⟩ := Function.ne_iff.1 h2
    exact mem_iUnion.2 ⟨θ, h1, hθ⟩
  · intro hN c hc δ hδ
    obtain ⟨d, h1, h2⟩ := part5 hS hl hN hc δ hδ
    have h3 : ∀ α ∈ S, ∀ β ∈ S, α < δ → β < δ → α ≠ β →
        Disjoint (c α \ Iio (d α)) (c β \ Iio (d β)) := by
      intro α hα β hβ h h' hne
      rcases lt_or_gt_of_ne hne with h4 | h4
      · exact h2 α hα β hβ h h' h4
      · exact (h2 β hβ α hα h' h h4).symm
    refine ⟨⟨d, h1, h3⟩, ?_⟩
    intro X f hX
    classical
    refine ⟨fun β => if h : ∃ α, (α ∈ S ∧ α < δ) ∧ β ∈ c α \ Iio (d α) then f h.choose β
      else hX.some, ?_⟩
    rintro α ⟨hα, hαδ⟩
    refine small_mono ?_ ((hc α hα).2.2 (d α) (h1 α hα hαδ))
    rintro β ⟨hβ, hne⟩
    refine ⟨hβ, ?_⟩
    by_contra hlt
    apply hne
    have hex : ∃ α, (α ∈ S ∧ α < δ) ∧ β ∈ c α \ Iio (d α) := ⟨α, ⟨hα, hαδ⟩, hβ, hlt⟩
    have h4 : hex.choose = α := by
      by_contra hn
      exact Set.disjoint_left.1 (h3 _ hex.choose_spec.1.1 α hα hex.choose_spec.1.2 hαδ hn)
        hex.choose_spec.2 ⟨hβ, hlt⟩
    simp only [dif_pos hex, h4]
