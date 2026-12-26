import OMAStatements.S_mo_310934
open OMA.S_mo_310934 MeasureTheory Metric Submodule
open scoped Pointwise RealInnerProductSpace ENNReal MatrixOrder

namespace Angular
variable {n : ℕ}

private theorem matchGram (u v : Fin n → Space n)
    (h : Matrix.gram ℝ u = Matrix.gram ℝ v) :
    ∃ e : Space n ≃ₗᵢ[ℝ] Space n, ∀ i, e (u i) = v i := by
  classical
  have hg (i j) : ⟪u i, u j⟫ = ⟪v i, v j⟫ := congrArg (fun A => A i j) h
  suffices H : ∀ s : Finset (Fin n), ∃ e : Space n ≃ₗᵢ[ℝ] Space n,
      ∀ i ∈ s, e (u i) = v i by
    simpa using H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ _, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨e, he⟩ := ih
    let r := (ℝ ∙ (e (u i) - v i))ᗮ.reflection
    refine ⟨e.trans r, ?_⟩
    intro j hj
    change r (e (u j)) = v j
    rcases Finset.mem_insert.mp hj with rfl | hj
    · apply reflection_sub
      rw [e.norm_map]
      have hn := hg j j
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hn
      nlinarith [norm_nonneg (u j), norm_nonneg (v j)]
    · refine Eq.trans (reflection_mem_subspace_eq_self ?_) (he j hj)
      rw [mem_orthogonal_singleton_iff_inner_right, inner_sub_left, e.inner_map_map,
        he j hj, hg, sub_self]

private theorem cellMeas (u : Fin n → Space n) : MeasurableSet (cell u) := by
  unfold cell
  simp only [Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const
    (continuous_const.inner continuous_subtype_val)).measurableSet

private theorem sameArea (u v : Fin n → Space n)
    (h : Matrix.gram ℝ u = Matrix.gram ℝ v) : area n (cell u) = area n (cell v) := by
  obtain ⟨e, he⟩ := matchGram u v h
  unfold area
  rw [Measure.toSphere_apply' _ (cellMeas u), Measure.toSphere_apply' _ (cellMeas v)]
  congr 1
  rw [← e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding
    (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' cell v))]
  congr 1
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨r, hr, e y, ⟨⟨e y, ?_⟩, ?_, rfl⟩, (map_smul e r (y : Space n)).symm⟩
    · simp
    · intro i
      change 0 ≤ ⟪v i, e (y : Space n)⟫
      rw [← he, e.inner_map_map]
      exact hy i
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, hxy⟩
    refine ⟨r, hr, e.symm y, ⟨⟨e.symm y, ?_⟩, ?_, rfl⟩, ?_⟩
    · simp
    · intro i
      change 0 ≤ ⟪u i, e.symm (y : Space n)⟫
      rw [← e.inner_map_map, he, e.apply_symm_apply]
      exact hy i
    · apply e.injective
      rw [map_smul, e.apply_symm_apply]
      exact hxy

private theorem formula (u : Fin n → Space n) (hu : ∀ i, ‖u i‖ = 1) :
    area n (cell u) = angleFormula (angles u) := by
  let G := Matrix.gram ℝ u
  have hG : (Matrix.of fun i j => -Real.cos (angles u i j)) = G := by
    ext i j
    simp [angles, Real.cos_pi_sub, InnerProductGeometry.cos_angle, hu, G, Matrix.gram_apply]
  unfold angleFormula
  rw [hG]
  apply sameArea
  rw [Matrix.gram_eq_conjTranspose_mul (EuclideanSpace.basisFun (Fin n) ℝ)
    (fun i => WithLp.toLp 2 (fun j => CFC.sqrt G j i))]
  change G = (CFC.sqrt G).conjTranspose * CFC.sqrt G
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self G (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_gram ℝ u))]

private theorem total (V : Finset (Space n)) (hV : V.Nonempty) :
    ∑ v ∈ V, defect V v = area n Set.univ := by
  have hm (v) : MeasurableSet (normals V v) := by
    unfold normals
    simp only [Set.ofPred_forall]
    exact (isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_le
      (continuous_const.inner continuous_subtype_val)
      (continuous_const.inner continuous_subtype_val)).measurableSet
  have hu : (⋃ v ∈ V, normals V v) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨v, hv, hmax⟩ := V.exists_max_image (fun w => ⟪w, (x : Space n)⟫) hV
    exact Set.mem_iUnion₂.mpr ⟨v, hv, hmax⟩
  unfold defect
  rw [← hu]
  symm
  refine measure_biUnion_finset₀ ?_ (fun v _ => (hm v).nullMeasurableSet)
  intro v hv w hw hne
  let K := LinearMap.ker (innerₗ (Space n) (v - w))
  have hK : K ≠ ⊤ := by
    intro hk
    have h : v - w ∈ K := by rw [hk]; trivial
    change ⟪v - w, v - w⟫ = 0 at h
    exact hne (sub_eq_zero.mp (inner_self_eq_zero.mp h))
  change (volume : Measure (Space n)).toSphere (normals V v ∩ normals V w) = 0
  rw [Measure.toSphere_apply' _ ((hm v).inter (hm w)), mul_eq_zero]
  right
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume K hK)
  rintro _ ⟨r, _, _, ⟨x, ⟨hx, hy⟩, rfl⟩, rfl⟩
  apply K.smul_mem
  change ⟪v - w, (x : Space n)⟫ = 0
  rw [inner_sub_left, sub_eq_zero]
  exact le_antisymm (hy v hv) (hx w hw)

end Angular

theorem OMA.solution : type_of% @OMA.S_mo_310934.main := by
  intro n _
  exact ⟨Angular.formula, Angular.total⟩
