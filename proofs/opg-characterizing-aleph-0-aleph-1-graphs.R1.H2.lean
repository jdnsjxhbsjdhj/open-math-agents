import OMAReductions.R_opg_characterizing_aleph_0_aleph_1_graphs_R1

open Cardinal SimpleGraph OMA.S_opg_characterizing_aleph_0_aleph_1_graphs

theorem OMA.solution : OMA.R_opg_characterizing_aleph_0_aleph_1_graphs_R1.H2 := by
  intro W H L R X Y hLR hXL hYR hYnc hdeg
  obtain ⟨hdisj, _, hadj, hcardL, hcardR, _⟩ := hLR
  have hYne : Y.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hYnc (h ▸ Set.countable_empty)
  obtain ⟨y0, hy0⟩ := hYne
  have hXinf : X.Infinite := (hdeg y0 hy0).mono Set.inter_subset_right
  have hXYdisj : Disjoint X Y := hdisj.mono hXL hYR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun x hxX hxY => Set.disjoint_left.mp hXYdisj hxX hxY
  · ext x
    exact ⟨fun _ => trivial, fun _ => x.2⟩
  · intro u v huv
    have huv' : H.Adj u.1 v.1 := huv
    constructor
    · intro huX
      have hvR : v.1 ∈ R := (hadj u.1 v.1 huv').mp (hXL huX)
      exact v.2.resolve_left fun hvX => Set.disjoint_left.mp hdisj (hXL hvX) hvR
    · intro hvY
      have huL : u.1 ∈ L := (hadj u.1 v.1 huv').mpr (hYR hvY)
      exact u.2.resolve_right fun huY => Set.disjoint_left.mp hdisj huL (hYR huY)
  · have e : ({x : (X ∪ Y : Set W) | x.1 ∈ X} : Set (X ∪ Y : Set W)) ≃ X :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Or.inl x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Cardinal.mk_congr e]
    apply le_antisymm
    · calc #X ≤ #L := Cardinal.mk_le_mk_of_subset hXL
        _ = ℵ₀ := hcardL
    · exact Cardinal.aleph0_le_mk_iff.mpr hXinf.to_subtype
  · have e : ({x : (X ∪ Y : Set W) | x.1 ∈ Y} : Set (X ∪ Y : Set W)) ≃ Y :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Or.inr x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Cardinal.mk_congr e]
    apply le_antisymm
    · calc #Y ≤ #R := Cardinal.mk_le_mk_of_subset hYR
        _ = ℵ₁ := hcardR
    · have hgt : ℵ₀ < #Y :=
        lt_of_not_ge fun hle =>
          hYnc (Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp hle))
      rw [← Cardinal.succ_aleph0]
      exact Order.succ_le_of_lt hgt
  · intro b hb
    have hsub : H.neighborSet b.1 ∩ X ⊆ Subtype.val '' (H.induce (X ∪ Y)).neighborSet b := by
      intro w hw
      exact ⟨⟨w, Or.inl hw.2⟩, hw.1, rfl⟩
    exact Set.Infinite.of_image Subtype.val ((hdeg b.1 hb).mono hsub)
