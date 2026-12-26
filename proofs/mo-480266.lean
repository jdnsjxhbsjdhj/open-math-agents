import OMAStatements.S_mo_480266

open OMA.S_mo_480266
open Set

namespace OMA.P_mo_480266

lemma mem_nklt {X : LogModel} {x : X.pts} :
    x ∈ nkltLocus X ↔ ∃ v, X.ld v ≤ 0 ∧ x ∈ X.center v := by
  simp only [nkltLocus, mem_iUnion, exists_prop]

lemma mem_other {X : LogModel} {s : X.vals} {x : X.pts} :
    x ∈ otherNkltLocus X s ↔ ∃ v, v ≠ s ∧ X.ld v ≤ 0 ∧ x ∈ X.center v := by
  simp only [otherNkltLocus, mem_iUnion, exists_prop]

lemma image_nklt (X Y : LogModel) (m : CrepantBirMorphism X Y) :
    m.π '' nkltLocus Y = nkltLocus X := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv, hyv⟩ := mem_nklt.mp hy
    refine mem_nklt.mpr ⟨m.valEquiv v, ?_, ?_⟩
    · rwa [← m.crepant v]
    · rw [← m.center_image v]
      exact ⟨y, hyv, rfl⟩
  · intro hx
    obtain ⟨v, hv, hxv⟩ := mem_nklt.mp hx
    have hx' : x ∈ m.π '' Y.center (m.valEquiv.symm v) := by
      simpa only [m.center_image, Equiv.apply_symm_apply]
    obtain ⟨y, hy, rfl⟩ := hx'
    refine ⟨y, mem_nklt.mpr ⟨m.valEquiv.symm v, ?_, hy⟩, rfl⟩
    simpa only [m.crepant, Equiv.apply_symm_apply]

lemma plt_iff (X : LogModel) (s : X.vals) :
    IsPLTAlong X s ↔ ¬ HasNkltMeeting X s := by
  constructor
  · rintro h ⟨v, hv, hld, hm⟩
    exact (not_lt_of_ge hld) (h v hv hm)
  · intro h v hv hm
    exact lt_of_not_ge fun hld => h ⟨v, hv, hld, hm⟩

lemma meeting_down (X Y : LogModel) (m : CrepantBirMorphism X Y) (s : X.vals) :
    HasNkltMeeting Y (m.valEquiv.symm s) → HasNkltMeeting X s := by
  rintro ⟨v, hv, hld, y, hyv, hys⟩
  refine ⟨m.valEquiv v, ?_, ?_, m.π y, ?_, ?_⟩
  · exact fun he => hv (m.valEquiv.symm_apply_eq.mpr he.symm).symm
  · rwa [← m.crepant v]
  · rw [← m.center_image v]
    exact ⟨y, hyv, rfl⟩
  · rw [← m.valEquiv.apply_symm_apply s, ← m.center_image]
    exact ⟨y, hys, rfl⟩

lemma meeting_up_at (X Y : LogModel) (m : CrepantBirMorphism X Y) (s : X.vals)
    (hc : NkltFiberConnected m) (hs : X.ld s = 0)
    (ho : @IsClosed Y.pts Y.instTop (otherNkltLocus Y (m.valEquiv.symm s)))
    (v : X.vals) (x : X.pts) (hv : v ≠ s) (hld : X.ld v ≤ 0)
    (hxv : x ∈ X.center v) (hxs : x ∈ X.center s) :
    ∃ w, w ≠ m.valEquiv.symm s ∧ Y.ld w ≤ 0 ∧
      ∃ y, y ∈ Y.center w ∧ y ∈ Y.center (m.valEquiv.symm s) ∧ m.π y = x := by
  letI := Y.instTop
  let t := m.valEquiv.symm s
  let w := m.valEquiv.symm v
  let F := nkltLocus Y ∩ m.π ⁻¹' {x}
  have hpre : IsPreconnected F := hc x
  have ht : Y.ld t ≤ 0 := by simp [t, m.crepant, hs]
  have hw : Y.ld w ≤ 0 := by simpa [w, m.crepant] using hld
  have hwt : w ≠ t := fun he => hv (m.valEquiv.symm.injective he)
  have hxt : x ∈ m.π '' Y.center t := by simpa [t, m.center_image] using hxs
  have hxw : x ∈ m.π '' Y.center w := by simpa [w, m.center_image] using hxv
  obtain ⟨a, ha, hax⟩ := hxt
  obtain ⟨b, hb, hbx⟩ := hxw
  have hcover : F ⊆ Y.center t ∪ otherNkltLocus Y t := by
    intro z hz
    obtain ⟨u, hu, hzu⟩ := mem_nklt.mp hz.1
    by_cases hut : u = t
    · subst u
      exact Or.inl hzu
    · exact Or.inr (mem_other.mpr ⟨u, hut, hu, hzu⟩)
  obtain ⟨y, hyF, hyt, hyo⟩ := isPreconnected_closed_iff.mp hpre _ _
    (Y.center_closed t) ho hcover
    ⟨a, ⟨mem_nklt.mpr ⟨t, ht, ha⟩, hax⟩, ha⟩
    ⟨b, ⟨mem_nklt.mpr ⟨w, hw, hb⟩, hbx⟩, mem_other.mpr ⟨w, hwt, hw, hb⟩⟩
  obtain ⟨u, hut, hu, hyu⟩ := mem_other.mp hyo
  exact ⟨u, hut, hu, y, hyu, hyt, hyF.2⟩

lemma meeting_iff (X Y : LogModel) (m : CrepantBirMorphism X Y) (s : X.vals)
    (hc : NkltFiberConnected m) (hs : X.ld s = 0)
    (ho : @IsClosed Y.pts Y.instTop (otherNkltLocus Y (m.valEquiv.symm s))) :
    HasNkltMeeting X s ↔ HasNkltMeeting Y (m.valEquiv.symm s) := by
  refine ⟨?_, meeting_down X Y m s⟩
  rintro ⟨v, hv, hld, x, hxv, hxs⟩
  obtain ⟨w, hw, hwld, y, hyw, hys, _⟩ := meeting_up_at X Y m s hc hs ho v x hv hld hxv hxs
  exact ⟨w, hw, hwld, y, hyw, hys⟩

lemma least_iff (X : LogModel) (s : X.vals) (h : ∀ v, 0 ≤ X.ld v) :
    IsLeast (ldMeeting X s) 0 ↔ HasNkltMeeting X s := by
  constructor
  · rintro ⟨⟨v, hv, hm, he⟩, _⟩
    exact ⟨v, hv, he.le, hm⟩
  · rintro ⟨v, hv, hld, hm⟩
    exact ⟨⟨v, hv, hm, le_antisymm hld (h v)⟩, fun _ ⟨w, _, _, he⟩ => he ▸ h w⟩

lemma disc_other : otherNkltLocus discY (discMor.valEquiv.symm false) = discY.center true := by
  ext x
  rw [mem_other]
  change (∃ v : Bool, v ≠ false ∧ (0 : ℚ) ≤ 0 ∧ x ∈ discY.center v) ↔ x ∈ discY.center true
  constructor
  · rintro ⟨v, hv, _, hx⟩
    cases v
    · exact (hv rfl).elim
    · exact hx
  · exact fun hx => ⟨true, Bool.noConfusion, le_rfl, hx⟩

lemma disc_no_conn : ¬ NkltFiberConnected discMor := by
  intro hc
  letI := discY.instTop
  let F := nkltLocus discY ∩ discMor.π ⁻¹' {()}
  have hpre : IsPreconnected F := hc ()
  have hcover : F ⊆ discY.center false ∪ discY.center true := by
    intro b _
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨b, _, hf, ht⟩ := isPreconnected_closed_iff.mp hpre _ _
    (discY.center_closed false) (discY.center_closed true) hcover
    ⟨false, ⟨mem_nklt.mpr ⟨false, le_rfl, rfl⟩, rfl⟩, rfl⟩
    ⟨true, ⟨mem_nklt.mpr ⟨true, le_rfl, rfl⟩, rfl⟩, rfl⟩
  exact Bool.noConfusion (hf.symm.trans ht)

end OMA.P_mo_480266

open OMA.P_mo_480266

theorem OMA.solution : type_of% @OMA.S_mo_480266.main := by
  refine ⟨image_nklt, ?_, meeting_up_at, ?_, ?_, ?_⟩
  · intro X Y m s h
    exact (plt_iff Y _).mpr fun hy => (plt_iff X s).mp h (meeting_down X Y m s hy)
  · intro X Y m s hc hs ho
    have hm := meeting_iff X Y m s hc hs ho
    exact ⟨hm, (plt_iff X s).trans (hm.not.trans (plt_iff Y _).symm)⟩
  · intro X Y m s hc hs ho hlc
    have hlcY : ∀ w, 0 ≤ Y.ld w := fun w => m.crepant w ▸ hlc (m.valEquiv w)
    exact (least_iff X s hlc).trans ((meeting_iff X Y m s hc hs ho).trans (least_iff Y _ hlcY).symm)
  · have hx : HasNkltMeeting discX false :=
      ⟨true, Bool.noConfusion, le_rfl, (), mem_univ (), mem_univ ()⟩
    have hy : ¬ HasNkltMeeting discY (discMor.valEquiv.symm false) := by
      rintro ⟨v, hv, _, b, hbv, hbf⟩
      exact hv (hbv.symm.trans hbf)
    refine ⟨rfl, ?_, disc_no_conn, hx, fun hp => (plt_iff discX false).mp hp hx, hy,
      (plt_iff discY _).mpr hy⟩
    rw [disc_other]
    exact discY.center_closed true
