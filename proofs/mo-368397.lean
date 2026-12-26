import OMAStatements.S_mo_368397

open OMA.S_mo_368397

private lemma stalk_map_bijective_of_local
    {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)]
    {F G : DirectSystem I} (η : DirectHom F G)
    (hinj : LocallyInjective η) (hsurj : LocallySurjective η) :
    Function.Bijective (Stalk.map η) := by
  constructor
  · intro s t hst
    refine Quotient.inductionOn₂ s t (fun a b hab => ?_) hst
    change Quotient.mk (stalkSetoid G) ⟨a.1, η.app a.1 a.2⟩ =
           Quotient.mk (stalkSetoid G) ⟨b.1, η.app b.1 b.2⟩ at hab
    have hrel : stalkRel G ⟨a.1, η.app a.1 a.2⟩ ⟨b.1, η.app b.1 b.2⟩ :=
      Quotient.exact hab
    obtain ⟨k, ha, hb, heq⟩ := hrel
    have heq' : η.app k (F.map ha a.2) = η.app k (F.map hb b.2) := by
      rw [η.naturality ha a.2, η.naturality hb b.2, heq]
    obtain ⟨m, hkm, hfm⟩ := hinj k (F.map ha a.2) (F.map hb b.2) heq'
    apply Quotient.sound
    refine ⟨m, ha.trans hkm, hb.trans hkm, ?_⟩
    rw [← F.map_comp ha hkm a.2, ← F.map_comp hb hkm b.2, hfm]
  · intro t
    refine Quotient.inductionOn t (fun b => ?_)
    obtain ⟨k, hbk, x, hx⟩ := hsurj b.1 b.2
    refine ⟨Quotient.mk (stalkSetoid F) ⟨k, x⟩, ?_⟩
    change Quotient.mk (stalkSetoid G) ⟨k, η.app k x⟩ =
           Quotient.mk (stalkSetoid G) b
    apply Quotient.sound
    refine ⟨k, le_refl k, hbk, ?_⟩
    rw [G.map_id, hx]

theorem OMA.solution : type_of% @OMA.S_mo_368397.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro I _ _ F G η hinj hsurj
    exact stalk_map_bijective_of_local η hinj hsurj
  · intro I _ _ F G η hbij
    apply stalk_map_bijective_of_local η
    · intro i x y hxy
      exact ⟨i, le_refl i, by rw [F.map_id, F.map_id]; exact (hbij i).1 hxy⟩
    · intro i y
      obtain ⟨x, hx⟩ := (hbij i).2 y
      exact ⟨i, le_refl i, x, by rw [G.map_id]; exact hx⟩
  · intro I _ _ F idH hid s
    refine Quotient.inductionOn s (fun a => ?_)
    change Quotient.mk (stalkSetoid F) ⟨a.1, idH.app a.1 a.2⟩ =
           Quotient.mk (stalkSetoid F) a
    rw [hid]
