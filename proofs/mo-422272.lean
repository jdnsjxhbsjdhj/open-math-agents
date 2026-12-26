import OMAStatements.S_mo_422272
import Mathlib

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_422272.main := by
  intro κ μ hκ hω P _ p0 C hcl hdense hclub A a _ hstat happ
  classical
  -- the requirement on a pair at stage x, given the set D of earlier conditions
  let R : κ.ord.ToType → Set P → P × κ.ord.ToType → Prop := fun x D r =>
    r.1 ≤ p0 ∧ (∀ p ∈ D, r.1 ≤ p) ∧ x < r.2 ∧ C r.1 r.2
  have hG : ∀ x D, ∃ r : P × κ.ord.ToType, (∃ r', R x D r') → R x D r := by
    intro x D
    by_cases h : ∃ r', R x D r'
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨(p0, x), fun h' => absurd h' h⟩
  choose G hG using hG
  obtain ⟨F, hF⟩ : ∃ F : Set κ.ord.ToType → κ.ord.ToType → P × κ.ord.ToType,
      ∀ s x, F s x = G x {p | ∃ y, y < x ∧ y ∈ s ∧ p = (F s y).1} := by
    refine ⟨fun s => (wellFounded_lt (α := κ.ord.ToType)).fix
      (fun x ih => G x {p | ∃ y, ∃ h : y < x, y ∈ s ∧ p = (ih y h).1}), ?_⟩
    intro s x
    dsimp only
    rw [WellFounded.fix_eq]
    simp only [exists_prop]
  -- locality
  have hloc : ∀ s t : Set κ.ord.ToType, ∀ x, (∀ y < x, (y ∈ s ↔ y ∈ t)) → F s x = F t x := by
    intro s t x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro hst
      rw [hF s x, hF t x]
      congr 1
      ext p
      constructor
      · rintro ⟨y, hy, hys, rfl⟩
        exact ⟨y, hy, (hst y hy).1 hys, by rw [ih y hy fun z hz => hst z (hz.trans hy)]⟩
      · rintro ⟨y, hy, hys, rfl⟩
        exact ⟨y, hy, (hst y hy).2 hys, by rw [ih y hy fun z hz => hst z (hz.trans hy)]⟩
  -- correctness
  have hgood : ∀ s : Set κ.ord.ToType, Cardinal.mk s ≤ μ → ∀ x,
      R x {p | ∃ y, y < x ∧ y ∈ s ∧ p = (F s y).1} (F s x) := by
    intro s hs x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      rw [hF s x]
      apply hG
      obtain ⟨q, hq0, hq⟩ := hcl (s ∩ Set.Iio x)
        ((Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans hs)
        (fun i => (F s i.1).1)
        (by
          intro i j hij
          rcases eq_or_lt_of_le hij with h | h
          · rw [h]
          · exact (ih j.1 j.2.2).2.1 _ ⟨i.1, h, i.2.1, rfl⟩)
        (fun i => (ih i.1 i.2.2).1)
      obtain ⟨q', g, hq', hg, hC⟩ := hdense q hq0 x
      refine ⟨(q', g), hq'.trans hq0, ?_, hg, hC⟩
      rintro p ⟨y, hy, hys, rfl⟩
      exact hq'.trans (hq ⟨y, hys, hy⟩)
  -- closing off
  have hmax : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hω.le
  have hb : ∀ β : κ.ord.ToType, ∃ c, ∀ α ≤ β, ∀ x ≤ β, (F (a α) x).2 < c := by
    intro β
    obtain ⟨d, hd⟩ := exists_gt β
    have hlt : Cardinal.mk ((fun z : κ.ord.ToType × κ.ord.ToType => (F (a z.1) z.2).2) ''
        (Set.Iio d ×ˢ Set.Iio d)) < κ := by
      refine Cardinal.mk_image_le.trans_lt ?_
      rw [Cardinal.mk_setProd]
      simpa using Cardinal.mul_lt_of_lt hω.le (Cardinal.mk_Iio_toType_ord_lt d)
        (Cardinal.mk_Iio_toType_ord_lt d)
    have hnc : ¬ IsCofinal ((fun z : κ.ord.ToType × κ.ord.ToType => (F (a z.1) z.2).2) ''
        (Set.Iio d ×ˢ Set.Iio d)) := by
      intro h
      have := Order.cof_le h
      rw [Ordinal.cof_toType, hκ.cof_ord] at this
      exact absurd hlt this.not_gt
    obtain ⟨c, hc⟩ := not_isCofinal_iff.1 hnc
    exact ⟨c, fun α hα x hx => hc _ ⟨(α, x), ⟨hα.trans_lt hd, hx.trans_lt hd⟩, rfl⟩⟩
  choose h hh using hb
  obtain ⟨g, hgA, hg⟩ := hstat h
  obtain ⟨B, _, hBμ, hBg, hBc, hBa⟩ := happ g hgA
  obtain ⟨q, hq0, hq⟩ := hcl B hBμ (fun i => (F B i.1).1)
    (by
      intro i j hij
      rcases eq_or_lt_of_le hij with h | h
      · rw [h]
      · exact (hgood B hBμ j.1).2.1 _ ⟨i.1, h, i.2, rfl⟩)
    (fun i => (hgood B hBμ i.1).1)
  refine ⟨q, g, hq0, hgA, hclub q g hq0 fun x hx => ?_⟩
  obtain ⟨y, hyB, hxy⟩ := hBc x hx
  obtain ⟨_, _, h3, h4⟩ := hgood B hBμ y
  refine ⟨(F B y).2, (F B y).1, hxy.trans h3, ?_, h4, hq ⟨y, hyB⟩⟩
  obtain ⟨α, hα, haα⟩ := hBa y (hBg y hyB)
  have e : F B y = F (a α) y := by
    apply hloc
    intro z hz
    rw [haα]
    exact ⟨fun hzB => ⟨hzB, hz⟩, fun hzB => hzB.1⟩
  rw [e]
  exact (hh (max α y) α (le_max_left _ _) y (le_max_right _ _)).trans
    (hg _ (max_lt hα (hBg y hyB)))
