import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1

open EuclideanGeometry Finset OMA.R_Erdos101_erdos_101_R5_H2_R1
open scoped Classical

private lemma collinear_image {A : Set ℝ²} (f : ℝ² →ᵃ[ℝ] ℝ²) (h : Collinear ℝ A) :
    Collinear ℝ (f '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simpa using collinear_empty ℝ _
  rw [collinear_iff_of_mem hp₀] at h
  obtain ⟨v, hv⟩ := h
  rw [collinear_iff_of_mem (Set.mem_image_of_mem f hp₀)]
  refine ⟨f.linear v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := hv p hp
  exact ⟨r, by rw [AffineMap.map_vadd, LinearMap.map_smul]⟩

private noncomputable def frame {q1 q2 q3 : ℝ²} (h : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²)) :
    ℝ² ≃ᵃ[ℝ] ℝ² :=
  let D : ℝ := (q2 0 - q1 0) * (q3 1 - q1 1) - (q2 1 - q1 1) * (q3 0 - q1 0)
  have hD : D ≠ 0 := mt (collinear_triple_iff_det_zero q1 q2 q3).mpr h
  let L : ℝ² ≃ₗ[ℝ] ℝ² :=
    { toFun := fun v => !₂[((q3 1 - q1 1) * v 0 - (q3 0 - q1 0) * v 1) / D,
                           ((q2 0 - q1 0) * v 1 - (q2 1 - q1 1) * v 0) / D]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring
      invFun := fun x => x 0 • (q2 - q1) + x 1 • (q3 - q1)
      left_inv := fun v => by
        ext i; fin_cases i <;> simp <;> field_simp [hD] <;> dsimp [D] <;> ring
      right_inv := fun x => by
        ext i; fin_cases i <;> simp <;> field_simp [hD] <;> dsimp [D] <;> ring }
  (AffineEquiv.vaddConst ℝ q1).symm.trans L.toAffineEquiv

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R1.H1 := by
  intro η _
  refine ⟨0, fun V W _ hWV hV q1 q2 q3 _ _ _ hnc hside hdeg hW => ?_⟩
  let T := frame hnc
  have hcardV := card_image_of_injective V T.injective
  have hdecomp (p : ℝ²) : (T p) 0 • (q2 - q1) + (T p) 1 • (q3 - q1) + q1 = p :=
    T.symm_apply_apply p
  refine ⟨V.image T, W.image T, hcardV, image_subset_image hWV, ?_,
    by rwa [hcardV, card_image_of_injective _ T.injective], ?_, ?_⟩
  · intro A hA hfin h5 hcol
    have hBV : T.symm '' A ⊆ V := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨v, hv, rfl⟩ := by simpa using hA hx
      simpa using hv
    exact hV _ hBV (hfin.image _) (by rw [T.symm.injective.injOn.ncard_image, h5])
      (collinear_image T.symm.toAffineMap hcol)
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨h12, h23, h31, -⟩ := hside x hx
    refine ⟨fun h0 => h31 ?_, fun h1 => h12 ?_, fun h01 => h23 ?_⟩
    · rw [Set.pair_comm, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(T x) 1, ?_⟩
      rw [AffineMap.lineMap_apply_module']
      conv_rhs => rw [← hdecomp x, h0]
      module
    · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(T x) 0, ?_⟩
      rw [AffineMap.lineMap_apply_module']
      conv_rhs => rw [← hdecomp x, h1]
      module
    · rw [Set.pair_comm, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(T x) 0, ?_⟩
      have h1 : (T x) 1 = 1 - (T x) 0 := by linarith
      rw [AffineMap.lineMap_apply_module']
      conv_rhs => rw [← hdecomp x, h1]
      module
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨A, hA, hAL⟩ := hdeg x hx
    have hminj : Function.Injective (fun L : AffineSubspace ℝ ℝ² => L.map T.toAffineMap) :=
      Function.LeftInverse.injective (g := fun L => L.map T.symm.toAffineMap) fun L => by
        dsimp only
        rw [AffineSubspace.map_map]
        have : T.symm.toAffineMap.comp T.toAffineMap = AffineMap.id ℝ ℝ² := by ext z; simp
        rw [this, AffineSubspace.map_id]
    refine ⟨A.image (·.map T.toAffineMap), by rwa [card_image_of_injective _ hminj, hcardV], ?_⟩
    intro L' hL'
    obtain ⟨L, hL, rfl⟩ := mem_image.mp hL'
    obtain ⟨hxL, ⟨a, ha, b, hb, hab, rfl⟩, hcnt⟩ := hAL L hL
    refine ⟨AffineSubspace.mem_map.mpr ⟨x, hxL, rfl⟩,
      ⟨T a, mem_image_of_mem T ha, T b, mem_image_of_mem T hb,
       T.injective.ne hab, by rw [AffineSubspace.map_span, Set.image_pair]; rfl⟩, ?_⟩
    rw [coe_image]
    change (T '' (line[ℝ, a, b] : Set ℝ²) ∩ T '' (V : Set ℝ²)).ncard = 4
    rwa [← Set.image_inter T.injective, T.injective.injOn.ncard_image]
