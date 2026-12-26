import OMAStatements.S_mo_467837

namespace OMA.H467837
open OMA.S_mo_467837

universe u

variable {R : Type u} [Ring R]

noncomputable def sw (n : ℕ) : Vec R →ₗ[Rᵐᵒᵖ] Vec R :=
  (Finsupp.domLCongr (Equiv.swap n (n+1)) : Vec R ≃ₗ[Rᵐᵒᵖ] Vec R).toLinearMap

lemma sw_apply (n : ℕ) (v : Vec R) (i : ℕ) : sw n v i = v (Equiv.swap n (n+1) i) := by
  simp [sw, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

lemma sw_sw (n : ℕ) (v : Vec R) : sw n (sw n v) = v := by
  ext i; simp [sw_apply]

lemma sw_inj (n : ℕ) : Function.Injective (sw (R := R) n) :=
  Function.LeftInverse.injective (sw_sw n)

lemma map_sw_sw (n : ℕ) (l : List (Vec R)) : (l.map (sw n)).map (sw n) = l := by
  simp [List.map_map, Function.comp_def, sw_sw]

lemma unimod_map (n : ℕ) {s : List (Vec R)} (h : Unimodular s) : Unimodular (s.map (sw n)) := by
  obtain ⟨hnd, hf⟩ := h
  refine ⟨hnd.map (sw_inj n), ?_⟩
  intro v hv
  obtain ⟨v0, hv0, rfl⟩ := List.mem_map.1 hv
  obtain ⟨f, hf1, hf2⟩ := hf v0 hv0
  refine ⟨f.comp (sw n), by simp [sw_sw, hf1], ?_⟩
  intro w hw hne
  obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hw
  simp only [LinearMap.comp_apply, sw_sw]
  exact hf2 w0 hw0 (fun h => hne (by rw [h]))

lemma mem_X_iff (n : ℕ) (δ : Rᵐᵒᵖ) (v : Vec R) : sw n v ∈ doubleSlice n δ ↔ v ∈ cut n δ := by
  simp only [doubleSlice, cut, singleSlice, Set.mem_setOf_eq, sw_apply]
  have h1 : Equiv.swap n (n+1) n = n+1 := Equiv.swap_apply_left _ _
  have h2 : Equiv.swap n (n+1) (n+1) = n := Equiv.swap_apply_right _ _
  have h3 : ∀ i, n + 1 < i → Equiv.swap n (n+1) i = i := fun i hi =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rw [h1, h2]
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨⟨a, fun i hi => ?_⟩, b⟩
    have := c i hi; rwa [h3 i hi] at this
  · rintro ⟨⟨a, c⟩, b⟩
    refine ⟨a, b, fun i hi => ?_⟩
    rw [h3 i hi]; exact c i hi

noncomputable def frameIso (n : ℕ) (δ : Rᵐᵒᵖ) (tail : List (Vec R)) :
    FramePoset (cut n δ) tail ≃o FramePoset (doubleSlice n δ) (tail.map (sw n)) where
  toFun s := ⟨s.val.map (sw n), by
    obtain ⟨h1, h2, h3⟩ := s.2
    refine ⟨by simpa using h1, ?_, ?_⟩
    · intro v hv
      obtain ⟨v0, hv0, rfl⟩ := List.mem_map.1 hv
      exact (mem_X_iff n δ v0).2 (h2 v0 hv0)
    · rw [← List.map_append]; exact unimod_map n h3⟩
  invFun t := ⟨t.val.map (sw n), by
    obtain ⟨h1, h2, h3⟩ := t.2
    refine ⟨by simpa using h1, ?_, ?_⟩
    · intro v hv
      obtain ⟨v0, hv0, rfl⟩ := List.mem_map.1 hv
      rw [← mem_X_iff, sw_sw]; exact h2 v0 hv0
    · have := unimod_map n h3
      rwa [List.map_append, map_sw_sw] at this⟩
  left_inv s := Subtype.ext (map_sw_sw n s.val)
  right_inv t := Subtype.ext (map_sw_sw n t.val)
  map_rel_iff' := by
    intro s t
    show (s.val.map (sw n)).Sublist (t.val.map (sw n)) ↔ s.val.Sublist t.val
    constructor
    · intro h
      have := h.map (sw n)
      rwa [map_sw_sw, map_sw_sw] at this
    · intro h; exact h.map _

lemma ct_transfer {P Q : Type u} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) (d : ℤ)
    (h : ConnectedThrough d (realization Q)) : ConnectedThrough d (realization P) := by
  let i0 : PartOrd.of Q ≅ PartOrd.of P := PartOrd.Iso.mk e.symm
  let i : realization Q ≅ realization P :=
    SSet.toTop.mapIso (PartOrd.nerveFunctor.mapIso i0)
  let hm := TopCat.homeoOfIso i
  refine ⟨fun hd => ⟨hm (h.1 hd).some⟩, fun j hj f => ?_⟩
  let g1 : C(realization P, realization Q) := ⟨hm.symm, hm.symm.continuous⟩
  let g2 : C(realization Q, realization P) := ⟨hm, hm.continuous⟩
  have := (h.2 j hj (g1.comp f)).comp_right g2
  have e2 : g2.comp (g1.comp f) = f := by
    ext x; simp [g1, g2]
  rwa [e2] at this

end OMA.H467837

open OMA.H467837 in
theorem OMA.solution : type_of% @OMA.S_mo_467837.main := by
  refine ⟨?_, ?_⟩
  · intro R _ n sdim δ _ d X A B H
    refine ⟨?_, ?_, ?_⟩
    · intro s hs t ht hst
      obtain ⟨h1, h2, h3, h4⟩ := hs
      refine ⟨ht, fun v hv => h2 v (hst.subset hv), ?_, ?_⟩
      · simp only [List.append_nil] at h3 ⊢; exact h3.sublist hst
      · intro v hv
        simp only [List.append_nil] at h4 hv ⊢
        obtain ⟨f, hf1, hf2⟩ := h4 v (hst.subset hv)
        exact ⟨f, hf1, fun w hw hne => hf2 w (hst.subset hw) hne⟩
    · have := H [] ⟨List.nodup_nil, by simp⟩
      simp only [List.length_nil, Nat.cast_zero, sub_zero] at this
      exact ct_transfer (frameIso n δ []) d this
    · intro s _
      have := H (s.val.map (sw n)) (unimod_map n (by simpa using s.2.2.2))
      rw [List.length_map] at this
      exact ct_transfer (frameIso n δ s.val) _ this
  · intro n k
    simp only [OMA.S_mo_467837.inductionSize]
    constructor <;> push_cast <;> simp <;> omega
