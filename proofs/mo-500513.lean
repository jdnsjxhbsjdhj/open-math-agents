import OMAStatements.S_mo_500513

open Topology Filter OMA.S_mo_500513

namespace OMA_Helpers

lemma changeSign {ε δ : ℂ} {W : Set Y} {f : Y → ℂ} (h : along ε W f) :
    along δ W f := by
  classical
  intro t ht
  obtain ⟨_, _, _, htU, g, hg, hf⟩ := h t ht
  obtain ⟨A, B, hoA, hoB, ha, hb, hd⟩ :=
    normal_separation (s := ({0, t.val} : Set ℂ)) (t := {1})
      (by simp) isClosed_singleton (by simp [Ne.symm t.property])
  have h0 : (0 : ℂ) ∈ A := ha (by simp)
  have htA : t.val ∈ A := ha (by simp)
  have h1 : (1 : ℂ) ∈ B := hb rfl
  have hn : ∀ x ∈ B, x ∉ A := fun _ hx hy => Set.disjoint_left.mp hd hy hx
  refine ⟨A ∪ B, hoA.union hoB, ⟨fun _ => Or.inr h1, fun _ => Or.inl h0⟩,
    Or.inl htA, fun x => if x ∈ A then g t else δ * g t, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rcases hx with hx | hx
    · filter_upwards [hoA.mem_nhds hx] with y hy
      simp [hy, hx]
    · filter_upwards [hoB.mem_nhds hx] with y hy
      simp [hn y hy, hn x hx]
  · simp [hn 1 h1, h0]
  · have hc : Tendsto (fun s : Y => s.val) (𝓝 t) (𝓝 t.val) :=
      continuous_subtype_val.continuousAt
    filter_upwards [hf, hc.eventually (hg.1 _ htU), hc (hoA.mem_nhds htA)] with s hs he ha'
    change s.val ∈ A at ha'
    rw [hs, if_pos ha']
    exact he

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_500513.main := by
  have rep : ∀ q ∈ Set.range nu, ∃ t : Y, nu t = q := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x = 1
    · subst x
      exact ⟨⟨0, zero_ne_one⟩, by simp [nu]⟩
    · exact ⟨⟨x, hx⟩, rfl⟩
  have lift : ∀ (p : Ambient) (t : Y), nu t = p.1 → ∃ a, shift a (graph t) = p := by
    intro p t ht
    exact ⟨p.2 - t.val, Prod.ext ht (add_sub_cancel _ _)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p a h
    simpa [shift] using congrArg Prod.snd h
  · intro p hp
    obtain ⟨t, ht⟩ := rep _ hp
    refine ⟨t, lift p t ht, ?_⟩
    rintro s ⟨a, ha⟩
    have e : nu s = nu t := (congrArg Prod.fst ha).trans ht.symm
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    apply Subtype.ext
    rw [h₁] at h₂
    by_cases hz : t.val * (t.val - 1) = 0
    · have hs := h₁.trans hz
      simp [sub_eq_zero, t.property, s.property] at hs hz
      exact hs.trans hz.symm
    · exact mul_right_cancel₀ hz h₂
  · intro Z hZ
    rcases hZ with hZ | rfl
    · left
      refine ⟨(fun t : Y => nu t) '' Z, hZ.image _, ?_⟩
      ext p
      constructor
      · rintro ⟨t, ht, a, rfl⟩
        exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, he⟩
        exact ⟨t, ht, lift p t he⟩
    · right
      ext p
      constructor
      · rintro ⟨t, _, a, rfl⟩
        exact ⟨t.val, rfl⟩
      · intro hp
        obtain ⟨t, ht⟩ := rep p.1 hp
        exact ⟨t, trivial, lift p t ht⟩
  · exact ⟨fun _ => 1, by simp [sections], fun h => one_ne_zero (congrFun h 0)⟩
  · intro g hg
    have hc : IsLocallyConstant g :=
      (IsLocallyConstant.iff_eventually_eq g).2 fun x => hg.1 x trivial
    have he := hc.apply_eq_of_preconnectedSpace
    have h := hg.2 trivial
    rw [he 1 0] at h
    funext x
    change g x = 0
    rw [he x 0]
    linear_combination h / 2
  · intro W _ f
    exact ⟨OMA_Helpers.changeSign, OMA_Helpers.changeSign⟩
