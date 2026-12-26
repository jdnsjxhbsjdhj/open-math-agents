import OMAStatements.S_mo_140551
import Mathlib

namespace OMA_Helpers
open Cardinal Ordinal Set OMA.S_mo_140551
universe u v w

lemma exOrd (A : Type u) (h : ℵ₀ ≤ #A) :
    ∃ (_ : LinearOrder A) (_ : WellFoundedLT A), ∀ x : A, #(Iic x) < #A := by
  classical
  obtain ⟨r, hr, hr'⟩ := Cardinal.exists_ord_eq A
  letI := linearOrderOfSTO r
  haveI : WellFoundedLT A := ⟨hr.wf⟩
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  have h1 : #(Iio x) < #A := mk_Iio_lt x hr'
  have h2 : Iic x = insert x (Iio x) := by ext y; simp [le_iff_eq_or_lt]
  rw [h2]
  exact (mk_insert_le).trans_lt (add_lt_of_lt h h1 (one_lt_aleph0.trans_le h))

lemma diff_big {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {A : Type u} (H N : Set A) (hH : κ ≤ #H)
    (hN : #N < κ) : κ ≤ #(H \ N : Set A) := by
  by_contra hc
  push Not at hc
  have h1 : H ⊆ (H \ N) ∪ N := by intro x hx; by_cases h : x ∈ N <;> simp [h, hx]
  exact absurd (hH.trans ((mk_le_mk_of_subset h1).trans (mk_union_le _ _)))
    (not_le.2 (add_lt_of_lt hκ hc hN))

lemma height_lt {T : Type u} {r : T → T → Prop} (h : Tree r) {a b : T} (hab : r a b) :
    height h a < height h b := Acc.rank_lt_of_rel (h.wf.apply b) hab

lemma height_ex {T : Type u} {r : T → T → Prop} (h : Tree r) (o : Ordinal.{u}) (b : T) :
    o < height h b → ∃ a, r a b ∧ height h a = o := by
  induction b using h.wf.induction with
  | _ b ih =>
    intro ho
    unfold height at ho
    rw [Acc.rank_eq, Ordinal.lt_iSup_iff] at ho
    obtain ⟨⟨a, ha⟩, ho⟩ := ho
    rw [Order.lt_succ_iff] at ho
    obtain he | hl := ho.eq_or_lt
    · exact ⟨a, ha, he.symm⟩
    · obtain ⟨c, hc, hc'⟩ := ih a ha hl
      exact ⟨c, h.trans _ _ _ hc ha, hc'⟩

lemma height_uniq {T : Type u} {r : T → T → Prop} (h : Tree r) {a b t : T}
    (ha : r a t ∨ a = t) (hb : r b t ∨ b = t) (he : height h a = height h b) : a = b := by
  have key : r a b ∨ a = b ∨ r b a := by
    rcases ha with ha | rfl
    · rcases hb with hb | rfl
      · exact h.lin _ _ _ ha hb
      · exact Or.inl ha
    · rcases hb with hb | rfl
      · exact Or.inr (Or.inr hb)
      · exact Or.inr (Or.inl rfl)
  rcases key with k | k | k
  · exact absurd he (height_lt h k).ne
  · exact k
  · exact absurd he (height_lt h k).ne'

lemma height_le {T : Type u} {r : T → T → Prop} (h : Tree r) (f : T → Ordinal.{u})
    (h1 : ∀ a b, r a b → f a < f b) (t : T) : height h t ≤ f t := by
  induction t using h.wf.induction with
  | _ t ih =>
    refine le_of_forall_lt fun o ho => ?_
    obtain ⟨a, ha, rfl⟩ := height_ex h o t ho
    exact (ih a ha).trans_lt (h1 _ _ ha)

lemma height_eq {T : Type u} {r : T → T → Prop} (h : Tree r) (f : T → Ordinal.{u})
    (h1 : ∀ a b, r a b → f a < f b) (h2 : ∀ b, ∀ o < f b, ∃ a, r a b ∧ f a = o) (t : T) :
    height h t = f t := by
  induction t using h.wf.induction with
  | _ t ih =>
    refine le_antisymm (height_le h f h1 t) (le_of_forall_lt fun o ho => ?_)
    obtain ⟨a, ha, rfl⟩ := h2 t o ho
    rw [← ih a ha]
    exact height_lt h ha

lemma low {κ : Cardinal.{u}} (hr : κ.IsRegular) {T : Type u} (f : T → Ordinal.{u})
    (hl : ∀ α < κ.ord, #{t // f t = α} < κ) (α : Ordinal.{u}) (hα : α < κ.ord) :
    #{t | f t < α} < κ := by
  have h1 : {t | f t < α} ⊆
      ⋃ i : α.ToType, {t | f t = typein (α := α.ToType) (· < ·) i} := by
    intro t ht
    obtain ⟨i, hi⟩ := typein_surj (α := α.ToType) (· < ·) (o := f t) (by simpa using ht)
    exact mem_iUnion.2 ⟨i, hi.symm⟩
  refine (mk_le_mk_of_subset h1).trans_lt ?_
  rw [card_iUnion_lt_iff_forall_of_isRegular hr (by simpa using lt_ord.1 hα)]
  intro i
  refine hl _ (lt_trans ?_ hα)
  simpa using typein_lt_type (α := α.ToType) (· < ·) i

lemma cofset {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hn : ¬ κ.IsRegular) :
    ∃ s : Set κ.ord.ToType, (∀ x, ∃ y ∈ s, x < y) ∧ #s < κ := by
  have hlt : κ.ord.cof < κ := by
    by_contra h
    exact hn ⟨hκ, not_lt.1 h⟩
  obtain ⟨s, hs, hs'⟩ := Order.exists_cof_eq κ.ord.ToType
  haveI := Cardinal.noMaxOrder hκ
  refine ⟨s, fun x => ?_, by rwa [hs', cof_toType]⟩
  obtain ⟨z, hz⟩ := exists_gt x
  obtain ⟨y, hy, hy'⟩ := hs z
  exact ⟨y, hy, hz.trans_le hy'⟩

theorem TP_regular {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (ht : TP κ) : κ.IsRegular := by
  by_contra hn
  obtain ⟨s, hs, hs'⟩ := cofset hκ hn
  let T := {p : s × κ.ord.ToType // p.2 < p.1.1}
  let r : T → T → Prop := fun p q => p.1.1 = q.1.1 ∧ p.1.2 < q.1.2
  have h : Tree r := by
    refine ⟨fun a b t h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩, ?_, ?_⟩
    · exact Subrelation.wf (r := InvImage (· < ·) fun p : T => p.1.2) (fun h => h.2)
        (InvImage.wf _ wellFounded_lt)
    · rintro ⟨⟨a, a'⟩, ha⟩ ⟨⟨b, b'⟩, hb⟩ ⟨⟨t, t'⟩, ht⟩ h1 h2
      obtain rfl : a = t := h1.1
      obtain rfl : b = a := h2.1
      rcases lt_trichotomy a' b' with h | h | h
      · exact Or.inl ⟨rfl, h⟩
      · subst h; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
  have hh : ∀ t : T, height h t = typein (α := κ.ord.ToType) (· < ·) t.1.2 := by
    refine height_eq h _ (fun a b hab => (typein_lt_typein _).2 hab.2) ?_
    intro b o ho
    obtain ⟨x, rfl⟩ := typein_surj (α := κ.ord.ToType) (· < ·) (ho.trans (typein_lt_type _ _))
    have hx : x < b.1.2 := (typein_lt_typein _).1 ho
    exact ⟨⟨(b.1.1, x), hx.trans b.2⟩, ⟨rfl, hx⟩, rfl⟩
  have hty : ∀ x : κ.ord.ToType, typein (α := κ.ord.ToType) (· < ·) x < κ.ord := fun x => by
    simpa using typein_lt_type (α := κ.ord.ToType) (· < ·) x
  have hsur : ∀ α < κ.ord, ∃ x : κ.ord.ToType, typein (α := κ.ord.ToType) (· < ·) x = α :=
    fun α hα => typein_surj (α := κ.ord.ToType) (· < ·) (by simpa using hα)
  obtain ⟨b, hb, hb'⟩ := ht T r h (fun t => by rw [hh]; exact hty _) (by
    intro α hα
    obtain ⟨x, rfl⟩ := hsur α hα
    constructor
    · obtain ⟨y, hy, hxy⟩ := hs x
      exact ⟨⟨(⟨y, hy⟩, x), hxy⟩, hh _⟩
    · refine lt_of_le_of_lt (mk_le_of_injective (β := s) (f := fun t => t.1.1.1) ?_) hs'
      rintro ⟨⟨⟨p, q⟩, h1⟩, h2⟩ ⟨⟨⟨p', q'⟩, h1'⟩, h2'⟩ he
      rw [hh] at h2 h2'
      obtain rfl : p = p' := he
      obtain rfl : q = q' := (typein_inj _).1 (h2.trans h2'.symm)
      rfl)
  obtain ⟨t0, ht0, -⟩ := hb' 0 (by rw [Cardinal.lt_ord, card_zero]; exact aleph0_pos.trans_le hκ)
  obtain ⟨t, ht, ht'⟩ := hb' _ (hty t0.1.1.1)
  rw [hh] at ht'
  have h1 : t.1.2 = t0.1.1.1 := (typein_inj _).1 ht'
  have h2 : t.1.1 = t0.1.1 := by
    rcases hb t ht t0 ht0 with h | h | h
    · exact h.1
    · rw [h]
    · exact h.1.symm
  have := t.2
  rw [h1, h2] at this
  exact lt_irrefl _ this

theorem Arrow_regular {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (ha : Arrow κ) : κ.IsRegular := by
  by_contra hn
  obtain ⟨s, hs, hs'⟩ := cofset hκ hn
  choose f hf hf' using hs
  obtain ⟨H, hH, h | h⟩ := ha κ.ord.ToType (fun a b => f a = f b) (by simp) (fun a b h => h.symm)
  · have hne : H.Nonempty := by
      rw [← nonempty_coe_sort, ← mk_ne_zero_iff, hH]
      exact (aleph0_pos.trans_le hκ).ne'
    obtain ⟨a, haH⟩ := hne
    have hsub : H ⊆ Iio (f a) := by
      intro b hb
      by_cases hab : a = b
      · subst hab; exact hf' _
      · rw [h a haH b hb hab]; exact hf' _
    have := mk_le_mk_of_subset hsub
    rw [hH] at this
    exact absurd this (not_le.2 (by simpa using mk_Iio_lt (f a) (by simp)))
  · refine absurd hH (ne_of_lt (lt_of_le_of_lt ?_ hs'))
    refine mk_le_of_injective (f := fun x : H => (⟨f x, hf x⟩ : s)) ?_
    intro x y hxy
    by_contra hne
    exact h x x.2 y y.2 (fun h => hne (Subtype.ext h)) (congrArg Subtype.val hxy)

lemma path {κ : Cardinal.{u}} (ha : Arrow κ) {A : Type u} [LinearOrder A]
    (hA : #A = κ) (hs : ∀ x : A, #(Iic x) < κ) {I : Type v} [LinearOrder I] [WellFoundedLT I]
    {Y : Type w} [LinearOrder Y] (F : A → I → Y) :
    ∃ H : Set A, #H = κ ∧ ∀ i, ∀ a a' : A, κ ≤ #{h | h ∈ H ∧ ∀ j ≤ i, F h j = F a j} →
      κ ≤ #{h | h ∈ H ∧ ∀ j ≤ i, F h j = F a' j} → ∀ j ≤ i, F a j = F a' j := by
  have big : ∀ X : Set A, κ ≤ #X → ∀ x, ∃ y ∈ X, x < y := by
    intro X hX x
    by_contra hc
    push Not at hc
    exact absurd (hX.trans (mk_le_mk_of_subset (show X ⊆ Iic x from hc))) (not_le.2 (hs x))
  let c : A → A → Prop := fun x y => ∃ j, (∀ k < j, F x k = F y k) ∧
    (F x j < F y j ∧ x < y ∨ F y j < F x j ∧ y < x)
  obtain ⟨H, hH, hc⟩ := ha A c hA (by
    rintro a b ⟨j, h1, h2⟩
    exact ⟨j, fun k hk => (h1 k hk).symm, h2.symm⟩)
  refine ⟨H, hH, fun i a a' h1 h2 => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨j, ⟨hji, hj⟩, hmin⟩ := wellFounded_lt.has_min {j | j ≤ i ∧ F a j ≠ F a' j} hne
  have hmin' : ∀ k < j, F a k = F a' k := by
    intro k hk
    by_contra h
    exact hmin k ⟨hk.le.trans hji, h⟩ hk
  have col : ∀ x y, x < y → (∀ k < j, F x k = F y k) → F x j ≠ F y j →
      (c x y ↔ F x j < F y j) := by
    intro x y hxy hk hne
    constructor
    · rintro ⟨l, hl, h⟩
      have hlj : l = j := by
        rcases lt_trichotomy l j with h' | h' | h'
        · have := hk l h'
          rcases h with h | h
          · exact absurd this h.1.ne
          · exact absurd this h.1.ne'
        · exact h'
        · exact absurd (hl j h') hne
      subst hlj
      rcases h with h | h
      · exact h.1
      · exact absurd hxy h.2.asymm
    · exact fun h => ⟨j, hk, Or.inl ⟨h, hxy⟩⟩
  obtain ⟨x, hx, -⟩ := big _ h1 a
  obtain ⟨y, hy, hxy⟩ := big _ h2 x
  obtain ⟨z, hz, hyz⟩ := big _ h1 y
  have e1 := col x y hxy
    (fun k hk => by rw [hx.2 k (hk.le.trans hji), hy.2 k (hk.le.trans hji), hmin' k hk])
    (by rw [hx.2 j hji, hy.2 j hji]; exact hj)
  have e2 := col y z hyz
    (fun k hk => by rw [hz.2 k (hk.le.trans hji), hy.2 k (hk.le.trans hji), hmin' k hk])
    (by rw [hz.2 j hji, hy.2 j hji]; exact hj.symm)
  rw [hx.2 j hji, hy.2 j hji] at e1
  rw [hz.2 j hji, hy.2 j hji] at e2
  rcases hc with hc | hc
  · exact absurd (e1.1 (hc x hx.1 y hy.1 hxy.ne)) (e2.1 (hc y hy.1 z hz.1 hyz.ne)).asymm
  · rcases lt_or_gt_of_ne hj with h | h
    · exact hc x hx.1 y hy.1 hxy.ne (e1.2 h)
    · exact hc y hy.1 z hz.1 hyz.ne (e2.2 h)

theorem Arrow_strong {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hr : κ.IsRegular) (ha : Arrow κ) :
    κ.IsStrongLimit := by
  classical
  refine ⟨(aleph0_pos.trans_le hκ).ne', fun l hl => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨A, rfl⟩ : ∃ A : Type u, #A = κ := ⟨κ.out, mk_out κ⟩
  obtain ⟨L, rfl⟩ : ∃ A : Type u, #A = l := ⟨l.out, mk_out l⟩
  obtain ⟨_, _, hs⟩ := exOrd A hκ
  obtain ⟨iL, iW⟩ := exists_wellOrder L
  have : #A ≤ #(L → Bool) := by simpa using hc
  obtain ⟨F⟩ := this
  obtain ⟨H, hH, hp⟩ := path ha rfl hs (fun a => F a)
  have claim : ∀ i : L, ∃ v : Bool, #{h | h ∈ H ∧ F h i ≠ v} < #A := by
    intro i
    refine (wellFounded_lt (α := L)).induction
      (C := fun i => ∃ v : Bool, #{h | h ∈ H ∧ F h i ≠ v} < #A) i ?_
    intro i ih
    by_contra hcon
    push Not at hcon
    choose v hv using ih
    let N : Set A := ⋃ j : Iio i, {h | h ∈ H ∧ F h j ≠ v j j.2}
    have hN : #N < #A := by
      rw [card_iUnion_lt_iff_forall_of_isRegular hr ((mk_set_le _).trans_lt hl)]
      exact fun j => hv j j.2
    have h1 := diff_big hκ _ N (hcon true) hN
    have h2 := diff_big hκ _ N (hcon false) hN
    have ne : ∀ X : Set A, #A ≤ #X → X.Nonempty := by
      intro X hX
      rw [← nonempty_coe_sort, ← mk_ne_zero_iff]
      exact ((aleph0_pos.trans_le hκ).trans_le hX).ne'
    obtain ⟨a, ha1, ha2⟩ := ne _ h1
    obtain ⟨b, hb1, hb2⟩ := ne _ h2
    have off : ∀ x ∈ H, x ∉ N → ∀ j, ∀ hj : j < i, F x j = v j hj := by
      intro x hx hxN j hj
      by_contra h
      exact hxN (mem_iUnion.2 ⟨⟨j, hj⟩, hx, h⟩)
    have h5 := hp i a b
      (h1.trans (mk_le_mk_of_subset (by
        rintro x ⟨hx1, hx2⟩
        refine ⟨hx1.1, fun j hj => ?_⟩
        rcases hj.eq_or_lt with rfl | hj
        · rw [Bool.eq_false_of_not_eq_true hx1.2, Bool.eq_false_of_not_eq_true ha1.2]
        · rw [off x hx1.1 hx2 j hj, off a ha1.1 ha2 j hj])))
      (h2.trans (mk_le_mk_of_subset (by
        rintro x ⟨hx1, hx2⟩
        refine ⟨hx1.1, fun j hj => ?_⟩
        rcases hj.eq_or_lt with rfl | hj
        · rw [Bool.eq_true_of_not_eq_false hx1.2, Bool.eq_true_of_not_eq_false hb1.2]
        · rw [off x hx1.1 hx2 j hj, off b hb1.1 hb2 j hj]))) i le_rfl
    rw [Bool.eq_false_of_not_eq_true ha1.2, Bool.eq_true_of_not_eq_false hb1.2] at h5
    exact Bool.noConfusion h5
  choose v hv using claim
  have hN : #(⋃ i, {h | h ∈ H ∧ F h i ≠ v i} : Set A) < #A := by
    rw [card_iUnion_lt_iff_forall_of_isRegular hr hl]
    exact hv
  have h1 := diff_big hκ H _ hH.ge hN
  have h2 := (one_lt_aleph0.trans_le hκ).trans_le h1
  rw [Cardinal.one_lt_iff_nontrivial] at h2
  obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩, hxy⟩ := h2
  refine hxy (Subtype.ext (F.injective (funext fun i => ?_)))
  have h3 : F x i = v i := by
    by_contra h; exact hx' (mem_iUnion.2 ⟨i, hx, h⟩)
  have h4 : F y i = v i := by
    by_contra h; exact hy' (mem_iUnion.2 ⟨i, hy, h⟩)
  exact h3.trans h4.symm

lemma tyK {κ : Cardinal.{u}} (x : κ.ord.ToType) :
    typein (α := κ.ord.ToType) (· < ·) x < κ.ord := by
  simpa using typein_lt_type (α := κ.ord.ToType) (· < ·) x

lemma ge_of_levels {κ : Cardinal.{u}} {T : Type u} (f : T → Ordinal.{u}) (b : Set T)
    (h : ∀ α < κ.ord, ∃ t ∈ b, f t = α) : κ ≤ #b := by
  choose g hg hg' using fun x : κ.ord.ToType => h _ (tyK x)
  have : #κ.ord.ToType ≤ #b := by
    refine mk_le_of_injective (f := fun x => (⟨g x, hg x⟩ : b)) fun x y hxy => ?_
    have h1 : g x = g y := congrArg Subtype.val hxy
    have h2 := hg' x
    rw [h1, hg' y] at h2
    exact ((typein_inj _).1 h2).symm
  simpa using this

theorem Arrow_TP {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hr : κ.IsRegular) (ha : Arrow κ) : TP κ := by
  classical
  intro T r h hh hl
  have hT : #T = κ := by
    refine le_antisymm ?_ ((ge_of_levels (height h) univ fun α hα => ?_).trans (mk_set_le _))
    · have h1 : (univ : Set T) ⊆
          ⋃ i : κ.ord.ToType, {t | height h t = typein (α := κ.ord.ToType) (· < ·) i} := by
        intro t _
        obtain ⟨i, hi⟩ := typein_surj (α := κ.ord.ToType) (· < ·) (o := height h t)
          (by simpa using hh t)
        exact mem_iUnion.2 ⟨i, hi.symm⟩
      rw [← mk_univ]
      refine (mk_le_mk_of_subset h1).trans (mk_iUnion_le_sum_mk.trans ?_)
      refine (sum_le_sum _ (fun _ => κ) fun i => (hl _ (tyK i)).2.le).trans ?_
      simp [mul_eq_self hκ]
    · obtain ⟨t, ht⟩ := (hl α hα).1
      exact ⟨t, mem_univ _, ht⟩
  obtain ⟨_, _, hs⟩ := exOrd T (hT ▸ hκ)
  rw [hT] at hs
  have exF : ∀ x α, ∃ y, ∀ z, (r z x ∨ z = x) → height h z = α → y = z := by
    intro x α
    by_cases hc : ∃ z, (r z x ∨ z = x) ∧ height h z = α
    · obtain ⟨z, hz, hz'⟩ := hc
      exact ⟨z, fun w hw hw' => height_uniq h hz hw (hz'.trans hw'.symm)⟩
    · exact ⟨x, fun z hz hz' => absurd ⟨z, hz, hz'⟩ hc⟩
  choose F hF using exF
  have le_trans' : ∀ a b c, (r a b ∨ a = b) → (r b c ∨ b = c) → (r a c ∨ a = c) := by
    rintro a b c (h1 | rfl) (h2 | rfl)
    · exact Or.inl (h.trans _ _ _ h1 h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr rfl
  have ex : ∀ t, ∀ α ≤ height h t, ∃ y, (r y t ∨ y = t) ∧ height h y = α := by
    intro t α hα
    rcases hα.eq_or_lt with rfl | hα
    · exact ⟨t, Or.inr rfl, rfl⟩
    · obtain ⟨y, hy, hy'⟩ := height_ex h _ _ hα
      exact ⟨y, Or.inl hy, hy'⟩
  have hE : ∀ t x, (r t x ∨ t = x) → ∀ j ≤ height h t, F x j = F t j := by
    intro t x htx j hj
    obtain ⟨y, hy, hy'⟩ := ex t j hj
    rw [hF x j y (le_trans' _ _ _ hy htx) hy', hF t j y hy hy']
  obtain ⟨H, hH, hp⟩ := path ha hT hs F
  have chain : ∀ s t, κ ≤ #{x | x ∈ H ∧ (r s x ∨ s = x)} →
      κ ≤ #{x | x ∈ H ∧ (r t x ∨ t = x)} → height h s ≤ height h t → (r s t ∨ s = t) := by
    intro s t h1 h2 hst
    have := hp (height h s) s t
      (h1.trans (mk_le_mk_of_subset fun x hx => ⟨hx.1, hE s x hx.2⟩))
      (h2.trans (mk_le_mk_of_subset fun x hx => ⟨hx.1, fun j hj => hE t x hx.2 j (hj.trans hst)⟩))
      _ le_rfl
    obtain ⟨y, hy, hy'⟩ := ex t _ hst
    rw [hF s _ s (Or.inr rfl) rfl, hF t _ y hy hy'] at this
    rwa [this]
  refine ⟨{t | κ ≤ #{x | x ∈ H ∧ (r t x ∨ t = x)}}, ?_, ?_⟩
  · intro s hs t ht
    rcases le_total (height h s) (height h t) with hst | hst
    · rcases chain s t hs ht hst with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases chain t s ht hs hst with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h.symm)
  · intro α hα
    by_contra hcon
    push Not at hcon
    have hbig := diff_big hκ H _ hH.ge (low hr (height h) (fun α hα => (hl α hα).2) α hα)
    have hsub : H \ {t | height h t < α} ⊆
        ⋃ t : {t // height h t = α}, {x | x ∈ H ∧ (r t x ∨ t = x)} := by
      rintro x ⟨hx, hx'⟩
      obtain ⟨y, hy, hy'⟩ := ex x α (not_lt.1 hx')
      exact mem_iUnion.2 ⟨⟨y, hy'⟩, hx, hy⟩
    refine absurd (hbig.trans (mk_le_mk_of_subset hsub)) (not_le.2 ?_)
    rw [card_iUnion_lt_iff_forall_of_isRegular hr (hl α hα).2]
    intro t
    by_contra hc
    exact hcon t (not_lt.1 hc) t.2

theorem TP_Arrow {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hr : κ.IsRegular) (hsl : κ.IsStrongLimit)
    (ht : TP κ) : Arrow κ := by
  classical
  rintro A c hA hc
  obtain ⟨_, _, hs⟩ := exOrd A (hA ▸ hκ)
  rw [hA] at hs
  obtain ⟨R, hR⟩ : ∃ R : A → A → Prop, ∀ x y, R x y ↔
      x < y ∧ ∀ z < x, R z y → (c z x ↔ c z y) :=
    ⟨fun x y => (wellFounded_lt (α := A)).fix (C := fun _ => Prop)
      (fun x ih => x < y ∧ ∀ z (hz : z < x), ih z hz → (c z x ↔ c z y)) x,
      fun x y => iff_of_eq (WellFounded.fix_eq _ _ _)⟩
  have hlt : ∀ {x y}, R x y → x < y := fun h => ((hR _ _).1 h).1
  have hcol : ∀ {z x y}, z < x → R z y → R x y → (c z x ↔ c z y) :=
    fun h1 h2 h3 => ((hR _ _).1 h3).2 _ h1 h2
  have h1 : ∀ x y, R x y → ∀ z, z < x → (R z x ↔ R z y) := by
    intro x y hxy z
    refine (wellFounded_lt (α := A)).induction (C := fun z => z < x → (R z x ↔ R z y)) z ?_
    intro z ih hz
    rw [hR z x, hR z y]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨hz.trans (hlt hxy), fun w hw hwy => ?_⟩
      rw [h w hw ((ih w hw (hw.trans hz)).2 hwy)]
      exact hcol (hw.trans hz) hwy hxy
    · rintro ⟨-, h⟩
      refine ⟨hz, fun w hw hwx => ?_⟩
      have hwy := (ih w hw (hw.trans hz)).1 hwx
      rw [h w hw hwy]
      exact (hcol (hw.trans hz) hwy hxy).symm
  have h : Tree R := by
    refine ⟨fun a b t hab hbt => (h1 b t hbt a (hlt hab)).1 hab,
      Subrelation.wf (fun h => hlt h) (wellFounded_lt (α := A)), fun a b t hat hbt => ?_⟩
    rcases lt_trichotomy a b with hab | hab | hab
    · exact Or.inl ((h1 b t hbt a hab).2 hat)
    · exact Or.inr (Or.inl hab)
    · exact Or.inr (Or.inr ((h1 a t hat b hab).2 hbt))
  have inj : ∀ α t t', height h t = α → height h t' = α →
      (∀ z z', R z t → R z' t' → height h z = height h z' → (c z t ↔ c z' t')) → t = t' := by
    intro α
    induction α using WellFoundedLT.induction with
    | _ α ih =>
      intro t t' e e' hcc
      have key : ∀ z z', R z t → R z' t' → height h z = height h z' → z = z' := by
        intro z z' hz hz' he
        refine ih (height h z) (e ▸ height_lt h hz) z z' rfl he.symm fun w w' hw hw' hww => ?_
        have a1 := h.trans _ _ _ hw hz
        have a2 := h.trans _ _ _ hw' hz'
        rw [hcol (hlt hw) a1 hz, hcol (hlt hw') a2 hz']
        exact hcc w w' a1 a2 hww
      have k1 : ∀ z, R z t → R z t' := by
        intro z hz
        obtain ⟨z', hz', he⟩ := height_ex h (height h z) t' (by rw [e', ← e]; exact height_lt h hz)
        rw [key z z' hz hz' he.symm]; exact hz'
      have k2 : ∀ z, R z t' → R z t := by
        intro z hz
        obtain ⟨z', hz', he⟩ := height_ex h (height h z) t (by rw [e, ← e']; exact height_lt h hz)
        rw [← key z' z hz' hz he]; exact hz'
      rcases lt_trichotomy t t' with hl | hl | hl
      · have := height_lt h ((hR t t').2 ⟨hl, fun z _ hz' => hcc z z (k2 z hz') hz' rfl⟩)
        exact absurd (e.trans e'.symm) this.ne
      · exact hl
      · have := height_lt h ((hR t' t).2 ⟨hl, fun z _ hz' => (hcc z z hz' (k1 z hz') rfl).symm⟩)
        exact absurd (e.trans e'.symm) this.ne'
  have hh : ∀ t, height h t < κ.ord := by
    intro t
    refine (height_le h (fun x => typein (α := A) (· < ·) x)
      (fun a b hab => (typein_lt_typein _).2 (hlt hab)) t).trans_lt ?_
    rw [lt_ord, card_typein]
    exact (mk_le_mk_of_subset (fun x (hx : x < t) => hx.le)).trans_lt (hs t)
  have small : ∀ α < κ.ord, #{t // height h t = α} < κ := by
    intro α hα
    refine lt_of_le_of_lt ?_ (hsl.isStrongPrelimit (lt_ord.1 hα))
    have : #{t // height h t = α} ≤ #(Set α.ToType) := by
      refine mk_le_of_injective (f := fun t => {i | ∃ z, R z t.1 ∧
        height h z = typein (α := α.ToType) (· < ·) i ∧ c z t.1}) ?_
      rintro ⟨t, e⟩ ⟨t', e'⟩ hE
      refine Subtype.ext (inj α t t' e e' fun z z' hz hz' he => ?_)
      obtain ⟨i, hi⟩ := typein_surj (α := α.ToType) (· < ·) (o := height h z)
        (by simpa [e] using height_lt h hz)
      have hE' := Set.ext_iff.1 hE i
      constructor
      · intro hcz
        obtain ⟨w, hw, hw', hcw⟩ := hE'.1 ⟨z, hz, hi.symm, hcz⟩
        rwa [height_uniq h (Or.inl hz') (Or.inl hw) (by rw [← he, ← hi, hw'])]
      · intro hcz
        obtain ⟨w, hw, hw', hcw⟩ := hE'.2 ⟨z', hz', by rw [← he, hi], hcz⟩
        rwa [height_uniq h (Or.inl hz) (Or.inl hw) (by rw [← hi, hw'])]
    simpa using this
  obtain ⟨b, hb, hb'⟩ := ht A R h hh fun α hα => ⟨by
    by_contra hne
    push Not at hne
    have hall : (univ : Set A) ⊆ {t | height h t < α} := by
      intro t _
      show height h t < α
      refine lt_of_not_ge fun hge => ?_
      rcases hge.eq_or_lt with e | e
      · exact hne t e.symm
      · obtain ⟨a, _, ha⟩ := height_ex h _ _ e
        exact hne a ha
    have := (mk_le_mk_of_subset hall).trans_lt (low hr (height h) small α hα)
    rw [mk_univ, hA] at this
    exact lt_irrefl _ this, small α hα⟩
  have hbig := ge_of_levels (height h) b hb'
  let b0 : Set A := {x | x ∈ b ∧ ∀ y ∈ b, R x y → c x y}
  let b1 : Set A := {x | x ∈ b ∧ ∀ y ∈ b, R x y → ¬ c x y}
  have hsub : b ⊆ b0 ∪ b1 := by
    intro x hx
    by_cases hx0 : ∀ y ∈ b, R x y → c x y
    · exact Or.inl ⟨hx, hx0⟩
    · push Not at hx0
      obtain ⟨y, hy, hxy, hn⟩ := hx0
      refine Or.inr ⟨hx, fun y' hy' hxy' => ?_⟩
      rcases hb y hy y' hy' with e | e | e
      · rwa [← hcol (hlt hxy) hxy' e]
      · rwa [← e]
      · rwa [hcol (hlt hxy') hxy e]
  have hor : κ ≤ #b0 ∨ κ ≤ #b1 := by
    by_contra hcon
    push Not at hcon
    exact absurd (hbig.trans ((mk_le_mk_of_subset hsub).trans (mk_union_le _ _)))
      (not_le.2 (add_lt_of_lt hκ hcon.1 hcon.2))
  have hup : ∀ X : Set A, #X ≤ κ := fun X => hA ▸ mk_set_le X
  rcases hor with h0 | h0
  · refine ⟨b0, le_antisymm (hup _) h0, Or.inl fun x hx y hy hxy => ?_⟩
    rcases hb x hx.1 y hy.1 with e | e | e
    · exact hx.2 y hy.1 e
    · exact absurd e hxy
    · exact hc _ _ (hy.2 x hx.1 e)
  · refine ⟨b1, le_antisymm (hup _) h0, Or.inr fun x hx y hy hxy hcxy => ?_⟩
    rcases hb x hx.1 y hy.1 with e | e | e
    · exact hx.2 y hy.1 e hcxy
    · exact absurd e hxy
    · exact hy.2 x hx.1 e (hc _ _ hcxy)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_140551.main := by
  refine ⟨fun κ hκ ht => OMA_Helpers.TP_regular hκ ht, fun κ hκ => ⟨⟨fun ha => ?_, fun h => ?_⟩,
    ⟨fun ha => ?_, fun h => ?_⟩⟩⟩
  · have hr := OMA_Helpers.Arrow_regular hκ.le ha
    exact ⟨OMA_Helpers.Arrow_strong hκ.le hr ha, OMA_Helpers.Arrow_TP hκ.le hr ha⟩
  · exact OMA_Helpers.TP_Arrow hκ.le (OMA_Helpers.TP_regular hκ.le h.2) h.1 h.2
  · have hr := OMA_Helpers.Arrow_regular hκ.le ha
    exact ⟨⟨hκ, hr.le_cof_ord, (OMA_Helpers.Arrow_strong hκ.le hr ha).isStrongPrelimit⟩,
      OMA_Helpers.Arrow_TP hκ.le hr ha⟩
  · exact OMA_Helpers.TP_Arrow hκ.le (OMA_Helpers.TP_regular hκ.le h.2) h.1.isStrongLimit h.2
