import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1

private def generated (g : Fin 9 → Equiv.Perm (Fin 32)) : Subgroup (Equiv.Perm (Fin 32)) :=
  Subgroup.closure (Set.range g)

private def rankAtLeastNine (G : Subgroup (Equiv.Perm (Fin 32))) : Prop :=
  ∀ T : Finset (Equiv.Perm (Fin 32)), Subgroup.closure (T : Set _) = G → 9 ≤ T.card

private lemma closure_eq_top_of_normalClosure_eq_top {G : Type} [Group G] [Finite G]
    (hp : IsPGroup 2 G) {T : Set G} (hT : Subgroup.normalClosure T = ⊤) :
    Subgroup.closure T = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent G := hp.isNilpotent
  rcases eq_top_or_exists_le_coatom (Subgroup.closure T) with h | ⟨K, hK, hle⟩
  · exact h
  · have : K.Normal :=
      Subgroup.NormalizerCondition.normal_of_coatom K Group.normalizerCondition_of_isNilpotent hK
    have hh : Subgroup.normalClosure T ≤ K :=
      Subgroup.normalClosure_le_normal (Set.Subset.trans Subgroup.subset_closure hle)
    exact False.elim (hK.1 (top_unique (hT ▸ hh)))

theorem relabel_rank_nine : H1 := by
  classical
  intro α _ hα S hp ht h8 h9
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : α ≃ Fin 32 := Fintype.equivFinOfCardEq hα
  let f : S →* Equiv.Perm (Fin 32) := e.permCongrHom.toMonoidHom.comp S.subtype
  have hf : Function.Injective f := e.permCongrHom.injective.comp S.subtype_injective
  have hRange : f.range = S.map e.permCongrHom.toMonoidHom := by
    ext a
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
  obtain ⟨P, hP⟩ := (hp.map e.permCongrHom.toMonoidHom).exists_le_sylow
  obtain ⟨T, hT, hT9⟩ := h9
  have hcl := closure_eq_top_of_normalClosure_eq_top hp hT
  let enum : Fin T.card ≃ T := T.equivFin.symm
  let g : Fin 9 → Equiv.Perm (Fin 32) := fun i =>
    if hi : i.val < T.card then f (enum ⟨i.val, hi⟩).1 else 1
  have hgen : generated g = f.range := by
    apply le_antisymm
    · rw [generated, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i.val < T.card
      · exact ⟨(enum ⟨i.val, hi⟩).1, by simp [g, hi]⟩
      · rw [show g i = 1 by simp [g, hi]]
        exact f.range.one_mem
    · rw [MonoidHom.range_eq_map, ← hcl, MonoidHom.map_closure]
      rw [Subgroup.closure_le]
      rintro _ ⟨s, hs, rfl⟩
      let j := enum.symm ⟨s, hs⟩
      have hj : j.val < T.card := j.isLt
      exact Subgroup.subset_closure ⟨⟨j.val, lt_of_lt_of_le hj hT9⟩, by simp [g, hj, j]⟩
  refine ⟨e, P, g, fun i => hP (hRange ▸ hgen ▸ Subgroup.subset_closure ⟨i, rfl⟩),
    hgen.trans hRange, ⟨?_⟩, ?_⟩
  · intro x y
    obtain ⟨s, hs⟩ := ht.exists_smul_eq (e.symm x) (e.symm y)
    refine ⟨⟨f s, ?_⟩, ?_⟩
    · change f s ∈ generated g
      rw [hgen]
      exact ⟨s, rfl⟩
    · change (e.permCongrHom s.1) x = y
      change s.1 (e.symm x) = e.symm y at hs
      simpa [Equiv.permCongrHom, Equiv.permCongr] using congrArg e hs
  · intro U hU
    change Subgroup.closure (U : Set _) = generated g at hU
    by_contra! hbad
    have hex (a : Equiv.Perm (Fin 32)) (ha : a ∈ U) : ∃ s : S, f s = a := by
      have hm := Subgroup.subset_closure (show a ∈ (U : Set _) from ha)
      have hmem : a ∈ f.range := hgen ▸ hU ▸ hm
      exact hmem
    let lift (a : Equiv.Perm (Fin 32)) : S := if ha : a ∈ U then (hex a ha).choose else 1
    have hlift (a) (ha : a ∈ U) : f (lift a) = a := by
      simpa only [lift, dif_pos ha] using (hex a ha).choose_spec
    have himage : f '' (↑(U.image lift) : Set S) = (U : Set _) := by
      rw [Finset.coe_image, Set.image_image]
      ext a
      constructor
      · rintro ⟨b, hb, rfl⟩
        simpa only [Function.comp_apply, hlift b hb] using hb
      · intro ha
        exact ⟨a, ha, hlift a ha⟩
    have hfull : Subgroup.closure (↑(U.image lift) : Set S) = ⊤ := by
      apply Subgroup.map_injective hf
      rw [MonoidHom.map_closure, himage, hU, hgen, ← MonoidHom.range_eq_map]
    apply h8
    exact ⟨U.image lift, top_unique (hfull ▸ Subgroup.closure_le_normalClosure),
      Finset.card_image_le.trans (by omega)⟩

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1.H1 :=
  OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1.relabel_rank_nine
