import OMAStatements.S_mo_485478

open Order

namespace OMA.S_mo_485478

variable {A : ZFSet.{0}} {α s t u x : Ordinal.{0}}
  {κ : Ordinal.{0} → Ordinal.{0}}
  {j : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Ordinal.{0}}

lemma Iteration.mapsBelow (I : Iteration α κ j) (hst : s ≤ t) (ht : t ≤ α)
    (hx : x < κ s) : j s t x < κ t := by
  rw [← I.top hst ht]
  exact I.mono hst ht hx.le (le_refl (κ s)) hx

lemma Iteration.inflates (I : Iteration α κ j) (hst : s ≤ t) (ht : t ≤ α)
    (hx : x ≤ κ s) : x ≤ j s t x := by
  induction x using WellFoundedLT.induction with | ind x ih
  by_contra! h
  have h' := h.le.trans hx
  exact (not_lt_of_ge (ih _ h h')) (I.mono hst ht h' hx h)

-- 直极限中的元素可以从任意指定起点之后的某个阶段取代表。
lemma Iteration.tailRep (I : Iteration α κ j) (hsu : s < u) (hu : u ≤ α)
    (hl : IsSuccLimit u) (hx : x < κ u) :
    ∃ t, s ≤ t ∧ t < u ∧ ∃ z < κ t, j t u z = x := by
  obtain ⟨t, ht, z, hz, he⟩ := I.direct u hu hl x hx
  rcases le_total s t with h | h
  · exact ⟨t, h, ht, z, hz, he⟩
  · exact ⟨s, le_rfl, hsu, j t s z, I.mapsBelow h (hsu.le.trans hu) hz,
      (I.comp h hsu.le hu z hz.le).trans he⟩

-- 只假设后继映射固定初段。在极限处若 x 上移，则 x 本身必由更小的序数表示。
lemma Iteration.tailFixed (I : Iteration α κ j) (hxs : x < s) (hx : x < κ s)
    (hst : s ≤ t) (ht : t ≤ α) : j s t x = x := by
  induction x using WellFoundedLT.induction generalizing s t with | ind x lower
  induction t using Ordinal.limitRecOn with
  | zero => exact absurd (hxs.trans_le hst) (not_lt_of_ge (show 0 ≤ x from bot_le))
  | add_one t ih =>
    rw [← succ_eq_add_one] at hst ht ⊢
    rcases hst.eq_or_lt with h | h
    · subst s
      exact I.ident ht x hx.le
    have hst' := lt_succ_iff.mp h
    have ht' := succ_le_iff.mp ht
    have he := ih hst' ht'.le
    have hxt := I.mapsBelow hst' ht'.le hx
    rw [he] at hxt
    rw [← I.comp hst' (le_succ t) ht x hx.le, he]
    exact I.fixed t ht' x (hxs.trans_le hst') hxt
  | limit t hl ih =>
    rcases hst.eq_or_lt with h | h
    · subst s
      exact I.ident ht x hx.le
    refine le_antisymm ?_ (I.inflates hst ht hx.le)
    by_contra! hmove
    obtain ⟨r, hsr, hrt, z, hz, he⟩ :=
      I.tailRep h ht hl (hmove.trans (I.mapsBelow hst ht hx))
    have hr := hrt.le.trans ht
    have hfix := ih r hrt hsr hr
    have hzx : z < x := by
      rw [← hfix]
      apply ((I.mono hrt.le ht).lt_iff_lt hz.le (I.mapsBelow hsr hr hx).le).mp
      rwa [he, I.comp hsr hrt.le ht x hx.le]
    have hzfix := lower z hzx (hzx.trans (hxs.trans_le hsr)) hz hrt.le ht
    exact hzx.ne (hzfix.symm.trans he)

-- 若复合映射的像有严格上界，沿直系统向前追溯到某个后继步骤的缺口。
lemma Iteration.successorGap (I : Iteration α κ j) (hsu : s ≤ u) (hu : u ≤ α)
    (gap : ∃ y < κ u, ∀ x < κ s, j s u x < y) :
    ∃ t, s ≤ t ∧ t < u ∧ ∃ y < κ (succ t), ∀ x < κ t, j t (succ t) x < y := by
  induction u using WellFoundedLT.induction with | ind u ih
  obtain ⟨y, hy, hb⟩ := gap
  have hlt : s < u := hsu.lt_of_ne (by
    rintro rfl
    exact (hb y hy).ne (I.ident hu y hy.le))
  -- 若某个较早阶段的像达到 y，就把上界拉回到那个阶段。
  by_cases h : ∃ r, s ≤ r ∧ r < u ∧ ∃ z < κ r, y ≤ j r u z
  · obtain ⟨r, hsr, hru, z, hz, he⟩ := h
    have hr := hru.le.trans hu
    have hb' : ∀ x < κ s, j s r x < z := by
      intro x hx
      apply ((I.mono hru.le hu).lt_iff_lt (I.mapsBelow hsr hr hx).le hz.le).mp
      rw [I.comp hsr hru.le hu x hx.le]
      exact (hb x hx).trans_le he
    obtain ⟨t, ht, htr, hgap⟩ := ih r hru hsr hr ⟨z, hz, hb'⟩
    exact ⟨t, ht, htr.trans hru, hgap⟩
  rcases isMin_or_mem_range_succ_or_isSuccLimit u with hmin | ⟨r, rfl⟩ | hl
  · exact (not_isMin_of_lt hlt hmin).elim
  · have hsr := lt_succ_iff.mp hlt
    exact ⟨r, hsr, lt_succ r, y, hy, fun z hz =>
      lt_of_not_ge fun he => h ⟨r, hsr, lt_succ r, z, hz, he⟩⟩
  · obtain ⟨r, hsr, hru, z, hz, he⟩ := I.tailRep hlt hu hl hy
    exact (h ⟨r, hsr, hru, z, hz, he.ge⟩).elim

-- 用一个无序对同时容纳阶段 u 和计算见证 w。输出 v ∈ u 即为稳定的判据。
lemma captureFormula {p : (Fin 4 → ZFSet.{0}) → Prop} (hp : DeltaZero A p) :
    DeltaZero A (fun e : Fin 2 → ZFSet.{0} =>
      ∃ u ∈ e 0, ∃ v ∈ u, ∃ w ∈ e 0, p ![w, v, u, e 1]) := by
  have hr : DeltaZero A (fun e : Fin 5 → ZFSet.{0} => p ![e 0, e 1, e 2, e 4]) := by
    have he : (fun e : Fin 5 → ZFSet.{0} => p ![e 0, e 1, e 2, e 4]) =
        (fun e => p (e ∘ ![0, 1, 2, 4])) := by
      funext e
      apply congrArg p
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact DeltaZero.reindex ![0, 1, 2, 4] hp
  exact DeltaZero.bex (0 : Fin 2) (DeltaZero.bex (0 : Fin 3) (DeltaZero.bex (2 : Fin 4) hr))

-- 每个点都能在 α 之前进入固定初段。此处只在外部选取阶段，尚未作统一选择。
lemma Iteration.capture (I : Iteration α κ j) (hl : IsSuccLimit α) (hs : s < α)
    (hx : x < κ s) : ∃ t, s ≤ t ∧ t < α ∧ j s t x < t := by
  have ha := I.mapsBelow hs.le le_rfl hx
  rw [I.terminal] at ha
  let t := max s (succ (j s α x))
  have hst : s ≤ t := le_max_left _ _
  have ht : t < α := max_lt hs (hl.succ_lt ha)
  have hle := I.inflates ht.le le_rfl (I.mapsBelow hst ht.le hx).le
  rw [I.comp hst ht.le le_rfl x hx.le] at hle
  exact ⟨t, hst, ht, hle.trans_lt ((lt_succ _).trans_le (le_max_right _ _))⟩

-- 收集所有点的计算见证。收集集的秩严格小于 α，给出统一的阶段上界。
lemma uniformCapture (H : CollectionModel A α) (hl : IsSuccLimit α)
    (I : Iteration α κ j) (E : EffectiveBelow A α κ j) (hs : s < α) :
    ∃ b, s ≤ b ∧ b < α ∧ ∀ x < κ s, ∃ t, s ≤ t ∧ t < b ∧ j s t x < t := by
  obtain ⟨p, hp, graph⟩ := E s hs
  have ha := H.ordinals _ (I.below s hs)
  have total : ∀ a ∈ (κ s).toZFSet, ∃ d ∈ A,
      ∃ u ∈ d, ∃ v ∈ u, ∃ w ∈ d, p ![w, v, u, a] := by
    intro a h
    obtain ⟨x, hx, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
    obtain ⟨t, hst, ht, hval⟩ := I.capture hl hs hx
    have hu := H.ordinals t ht
    have hv := H.ordinals _ (hval.trans ht)
    obtain ⟨w, hw, hwit⟩ := (graph x hx _ hu _ hv).mpr ⟨t, hst, ht, rfl, rfl⟩
    exact ⟨_, H.pairing _ hu _ hw, _, ZFSet.mem_pair.mpr (.inl rfl),
      _, Ordinal.toZFSet_mem_toZFSet_iff.mpr hval, w, ZFSet.mem_pair.mpr (.inr rfl), hwit⟩
  obtain ⟨B, hB, hcover⟩ := H.collect _ (captureFormula hp) _ ha total
  have hBlt := ZFSet.rank_lt_of_mem hB
  rw [H.height] at hBlt
  refine ⟨max s B.rank, le_max_left _ _, max_lt hs hBlt, ?_⟩
  intro x hx
  obtain ⟨d, hd, u, hu, v, hv, w, hw, hwit⟩ :=
    hcover _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hx)
  have hdA := H.transitive.mem_trans hd hB
  have huA := H.transitive.mem_trans hu hdA
  have hvA := H.transitive.mem_trans hv huA
  have hwA := H.transitive.mem_trans hw hdA
  obtain ⟨t, hst, _, rfl, rfl⟩ := (graph x hx _ huA _ hvA).mp ⟨w, hwA, hwit⟩
  have ht := (ZFSet.rank_lt_of_mem hu).trans (ZFSet.rank_lt_of_mem hd)
  rw [Ordinal.rank_toZFSet] at ht
  exact ⟨t, hst, ht.trans_le (le_max_right _ _), Ordinal.toZFSet_mem_toZFSet_iff.mp hv⟩

end OMA.S_mo_485478

open OMA.S_mo_485478

theorem OMA.solution : type_of% @OMA.S_mo_485478.main := by
  intro A α κ j H hl I E s hs
  obtain ⟨b, hsb, hb, hcap⟩ := uniformCapture H hl I E hs
  have stable : ∀ t, b ≤ t → t ≤ α →
      ∀ x < κ s, j s t x = j s α x ∧ j s α x < b := by
    intro t hbt ht x hx
    obtain ⟨r, hsr, hrb, hv⟩ := hcap x hx
    have hr := hrb.trans hb
    have hval := I.mapsBelow hsr hr.le hx
    have hrt := hrb.le.trans hbt
    have he : j s α x = j s r x :=
      (I.comp hsr hr.le le_rfl x hx.le).symm.trans (I.tailFixed hv hval hr.le le_rfl)
    rw [he, ← I.comp hsr hrt ht x hx.le]
    exact ⟨I.tailFixed hv hval hrt ht, hv.trans hrb⟩
  refine ⟨⟨b, hsb, hb, stable⟩, I.successorGap hs.le le_rfl ⟨b, ?_, ?_⟩⟩
  · rwa [I.terminal]
  · exact fun x hx => (stable α hb.le le_rfl x hx).2
