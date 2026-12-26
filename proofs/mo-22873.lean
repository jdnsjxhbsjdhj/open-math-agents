import OMAStatements.S_mo_22873

open OMA.S_mo_22873

variable {ρ : ℕ}

private lemma curve_mem {s : Set (Fin ρ → ℝ)} {x : Fin ρ → ℝ} (hx : x ∈ s) :
    x ∈ curveCone s :=
  (PointedCone.hull ℝ s).le_topologicalClosure (Submodule.subset_span hx)

private lemma curveCone_le {s : Set (Fin ρ → ℝ)} {K : ProperCone ℝ (Fin ρ → ℝ)}
    (h : ∀ x ∈ s, x ∈ K) : curveCone s ≤ K :=
  Submodule.closure_le.mpr (Submodule.span_le.mpr (fun x hx => h x hx))

-- 在生成元上得到的范数下界可以传到整个闭凸锥。
private lemma extend_bound {s : Set (Fin ρ → ℝ)} (F : (Fin ρ → ℝ) →L[ℝ] ℝ)
    (h : ∀ x ∈ s, ‖x‖ ≤ F x) : ∀ x ∈ curveCone s, ‖x‖ ≤ F x := by
  have hsub : (PointedCone.hull ℝ s : Set (Fin ρ → ℝ)) ⊆ {x | ‖x‖ ≤ F x} := by
    intro x hx
    change ‖x‖ ≤ F x
    induction hx using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact (norm_add_le x y).trans (add_le_add hx hy)
    | smul a x _ hx =>
      change ‖a.val • x‖ ≤ F (a.val • x)
      rw [norm_smul_of_nonneg a.property, map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hx a.property
  exact fun _ hx => closure_minimal hsub (isClosed_le continuous_norm F.continuous) hx

-- 原闭锥和单位球面的交是紧集，因此可把原泛函放大到控制范数。
private lemma normalize_positive (K : ProperCone ℝ (Fin ρ → ℝ))
    (H : (Fin ρ → ℝ) →L[ℝ] ℝ) (hH : ∀ x ∈ K, x ≠ 0 → 0 < H x) :
    ∃ A : (Fin ρ → ℝ) →L[ℝ] ℝ, ∀ x ∈ K, ‖x‖ ≤ A x := by
  have hc := (isCompact_sphere (0 : Fin ρ → ℝ) 1).inter_right K.isClosed
  have hp : ∀ x ∈ Metric.sphere (0 : Fin ρ → ℝ) 1 ∩ (K : Set (Fin ρ → ℝ)), 0 < H x := by
    intro x hx
    apply hH x hx.2
    have hnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx.1
    exact norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  obtain ⟨r, hr, hmin⟩ := hc.exists_forall_le' H.continuous.continuousOn hp
  refine ⟨r⁻¹ • H, fun x hx => ?_⟩
  rcases eq_or_ne x 0 with rfl | hne
  · simp
  have hx' := hmin (‖x‖⁻¹ • x)
    ⟨mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hne),
      ProperCone.smul_mem K hx (by positivity)⟩
  rw [map_smul, smul_eq_mul, le_inv_mul_iff₀' (norm_pos_iff.mpr hne)] at hx'
  change ‖x‖ ≤ r⁻¹ * H x
  exact (le_inv_mul_iff₀ hr).mpr hx'

-- 放大 ρ + 1 倍后逐坐标取整，配对误差至多为 ρ 倍的无穷范数。
private lemma integral_positive (K : ProperCone ℝ (Fin ρ → ℝ))
    (F : (Fin ρ → ℝ) →L[ℝ] ℝ) (hF : ∀ x ∈ K, ‖x‖ ≤ F x) :
    ∃ D : Fin ρ → ℤ, ∀ x ∈ K, x ≠ 0 → 0 < (fun j => (D j : ℝ)) ⬝ᵥ x := by
  obtain ⟨v, hv⟩ := (dotProductEquiv ℝ (Fin ρ)).surjective (((ρ : ℝ) + 1) • F.toLinearMap)
  let D : Fin ρ → ℤ := fun j => ⌊v j⌋
  let w : Fin ρ → ℝ := fun j => (D j : ℝ)
  refine ⟨D, fun x hx hne => ?_⟩
  have hvx : v ⬝ᵥ x = ((ρ : ℝ) + 1) * F x := DFunLike.congr_fun hv x
  have herr : (v - w) ⬝ᵥ x ≤ (ρ : ℝ) * ‖x‖ := by
    calc
      _ ≤ ∑ _j : Fin ρ, ‖x‖ := by
        apply Finset.sum_le_sum
        intro j _
        have ht : 0 ≤ v j - w j := sub_nonneg.mpr (Int.floor_le _)
        have ht' : v j - w j ≤ 1 := sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le
        have hxj : x j ≤ ‖x‖ := (Real.le_norm_self _).trans (norm_le_pi_norm x j)
        exact (mul_le_mul_of_nonneg_left hxj ht).trans
          ((mul_le_mul_of_nonneg_right ht' (norm_nonneg _)).trans (one_mul _).le)
      _ = _ := by simp
  rw [sub_dotProduct, hvx] at herr
  change 0 < w ⬝ᵥ x
  have hscale := mul_le_mul_of_nonneg_left (hF x hx) (show 0 ≤ (ρ : ℝ) + 1 by positivity)
  linarith only [hscale, herr, norm_pos_iff.mpr hne]

-- 每个旧的非中心曲线类都等于其新类加上 m i 倍的新直线类。
private lemma necessary {ι : Type} (ℓ : Fin ρ → ℝ) (c : ι → Fin ρ → ℝ)
    (m : ι → ℝ) (hℓ : ℓ ≠ 0) (hm : ∀ i, 0 ≤ m i)
    (F : (Fin ρ → ℝ) →L[ℝ] ℝ)
    (hF : ∀ x ∈ curveCone (insert (-ℓ) (Set.range fun i => c i + m i • ℓ)),
      x ≠ 0 → 0 < F x) :
    ℓ ∉ curveCone (Set.range c) ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ i, m i ≤ B * ‖c i‖ := by
  let K := curveCone (insert (-ℓ) (Set.range fun i => c i + m i • ℓ))
  have hl : -ℓ ∈ K := curve_mem (Set.mem_insert _ _)
  have hi (i : ι) : c i + m i • ℓ ∈ K :=
    curve_mem (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  have hn : 0 < -F ℓ := by
    rw [← map_neg]
    exact hF _ hl (neg_ne_zero.mpr hℓ)
  constructor
  · have hsub : curveCone (Set.range c) ≤ K := by
      apply curveCone_le
      rintro _ ⟨i, rfl⟩
      have hmem : c i + m i • ℓ + m i • (-ℓ) ∈ K :=
        K.add_mem (hi i) (ProperCone.smul_mem K hl (hm i))
      rwa [smul_neg, add_neg_cancel_right] at hmem
    intro he
    exact (neg_pos.mp hn).not_ge (hF ℓ (hsub he) hℓ).le
  · refine ⟨‖F‖ / (-F ℓ), div_nonneg (norm_nonneg _) hn.le, fun i => ?_⟩
    have hnew : 0 ≤ F (c i + m i • ℓ) := by
      rcases eq_or_ne (c i + m i • ℓ) 0 with h | h
      · rw [h, map_zero]
      · exact (hF _ (hi i) h).le
    rw [map_add, map_smul, smul_eq_mul] at hnew
    rw [div_mul_eq_mul_div, le_div_iff₀ hn]
    have hbound := (Real.le_norm_self (F (c i))).trans (F.le_opNorm (c i))
    linarith only [hnew, hbound]

-- 用分离泛函 L 调整 A，使新直线类的取值恰好为 ‖ℓ‖。
private lemma sufficient {ι : Type} (ℓ : Fin ρ → ℝ) (c : ι → Fin ρ → ℝ)
    (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (A : (Fin ρ → ℝ) →L[ℝ] ℝ)
    (hA : ∀ x ∈ curveCone (insert ℓ (Set.range c)), ‖x‖ ≤ A x)
    (hsep : ℓ ∉ curveCone (Set.range c)) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ i, m i ≤ B * ‖c i‖) :
    ∃ D : Fin ρ → ℤ,
      ∀ x ∈ curveCone (insert (-ℓ) (Set.range fun i => c i + m i • ℓ)),
        x ≠ 0 → 0 < (fun j => (D j : ℝ)) ⬝ᵥ x := by
  obtain ⟨L, hL, hneg⟩ := ProperCone.hyperplane_separation_point _ hsep
  let a := 1 + 2 * B * ‖ℓ‖
  let b := (-‖ℓ‖ - a * A ℓ) / L ℓ
  have ha : 0 ≤ a := by unfold a; positivity
  have hal : 0 ≤ A ℓ := (norm_nonneg _).trans (hA ℓ (curve_mem (Set.mem_insert _ _)))
  have hbn : 0 ≤ b :=
    div_nonneg_of_nonpos (sub_nonpos.mpr ((neg_nonpos.mpr (norm_nonneg _)).trans
      (mul_nonneg ha hal))) hneg.le
  let F : (Fin ρ → ℝ) →L[ℝ] ℝ := a • A + b • L
  have hfl : F ℓ = -‖ℓ‖ := by
    change a * A ℓ + ((-‖ℓ‖ - a * A ℓ) / L ℓ) * L ℓ = -‖ℓ‖
    rw [div_mul_cancel₀ _ hneg.ne]
    ring
  apply integral_positive _ F
  apply extend_bound
  rintro x (rfl | ⟨i, rfl⟩)
  · rw [norm_neg, map_neg, hfl, neg_neg]
  · have hci := hA (c i) (curve_mem (Set.mem_insert_of_mem _ (Set.mem_range_self i)))
    have hli := hL (c i) (curve_mem (Set.mem_range_self i))
    have hfc : a * ‖c i‖ ≤ F (c i) :=
      (mul_le_mul_of_nonneg_left hci ha).trans
        (le_add_of_nonneg_right (mul_nonneg hbn hli))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul_of_nonneg (hm i), map_add, map_smul, smul_eq_mul, hfl]
    unfold a at hfc
    linarith only [hfc, mul_le_mul_of_nonneg_right (hb i) (norm_nonneg ℓ)]

theorem OMA.solution : type_of% @OMA.S_mo_22873.main := by
  rintro ρ ι ℓ c m hℓ hm ⟨H, hH⟩
  constructor
  · rintro ⟨D, hD⟩
    let F := (dotProductEquiv ℝ (Fin ρ) (fun j => (D j : ℝ))).toContinuousLinearMap
    exact necessary ℓ c m hℓ hm F hD
  · rintro ⟨hsep, B, hB, hb⟩
    obtain ⟨A, hA⟩ := normalize_positive _ H hH
    exact sufficient ℓ c m hm A hA hsep B hB hb
