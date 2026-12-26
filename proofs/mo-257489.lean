import OMAStatements.S_mo_257489

open OMA.S_mo_257489
open MO257489
open scoped Topology

private lemma unit_norm (x : S) : ‖(x : E)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.property

private lemma unit_ne (x : S) : (x : E) ≠ 0 :=
  norm_ne_zero_iff.mp ((unit_norm x).trans_ne one_ne_zero)

/-- The inverse of radial projection, constructed using the gauge of K. -/
private lemma radial (K : Set E) (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (0 : E) ∈ interior K) :
    ∃ r : S → ↥(frontier K), Continuous r ∧ Function.Surjective r ∧
      ∀ u, NormedSpace.normalize (r u : E) = (u : E) := by
  have h0 : K ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp hi
  have hp (x : S) : 0 < gauge K (x : E) :=
    (gauge_pos (absorbent_nhds_zero h0)
      (NormedSpace.isVonNBounded_of_isBounded ℝ hk.isBounded)).mpr (unit_ne x)
  let r : S → ↥(frontier K) := fun x =>
    ⟨(gauge K (x : E))⁻¹ • (x : E), by
      apply (gauge_eq_one_iff_mem_frontier hc h0).mp
      rw [gauge_smul_of_nonneg (inv_pos.mpr (hp x)).le, smul_eq_mul,
        inv_mul_cancel₀ (hp x).ne']⟩
  refine ⟨r, ?_, ?_, ?_⟩
  · exact ((((continuous_gauge hc h0).comp continuous_subtype_val).inv₀
      (fun x => (hp x).ne')).smul continuous_subtype_val).subtype_mk _
  · intro x
    have hx : gauge K (x : E) = 1 :=
      (gauge_eq_one_iff_mem_frontier hc h0).mpr x.property
    have hn : (x : E) ≠ 0 := by
      intro h
      rw [h, gauge_zero] at hx
      exact zero_ne_one hx
    refine ⟨⟨NormedSpace.normalize (x : E),
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hn)⟩, Subtype.ext ?_⟩
    change (gauge K (‖(x : E)‖⁻¹ • (x : E)))⁻¹ • (‖(x : E)‖⁻¹ • (x : E)) = (x : E)
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), smul_eq_mul, hx,
      mul_one, inv_inv, smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]
  · intro x
    change NormedSpace.normalize ((gauge K (x : E))⁻¹ • (x : E)) = (x : E)
    rw [NormedSpace.normalize_smul_of_pos (inv_pos.mpr (hp x)),
      NormedSpace.normalize_eq_self_of_norm_eq_one (unit_norm x)]

private lemma identify (B : Type) [TopologicalSpace B] [T2Space B]
    (h : ChordCondition B) : Nonempty (B ≃ₜ Quotient antipodal) := by
  obtain ⟨K, hk, hc, hi, p, cp, sp, many, line⟩ := h
  obtain ⟨r, cr, sr, nr⟩ := radial K hk hc hi
  let f : C(S, B) := ⟨p ∘ r, cp.comp cr⟩
  have pair (x y : S) (hne : x ≠ y) (he : f x = f y) : (y : E) = -(x : E) := by
    obtain ⟨t, ht⟩ := line (r x) (r y) he
    have hy := nr y
    rw [ht] at hy
    rcases lt_trichotomy t 0 with hn | hz | hp
    · rw [NormedSpace.normalize_smul_of_neg hn, nr] at hy
      exact hy.symm
    · rw [hz, zero_smul, NormedSpace.normalize_zero_eq_zero] at hy
      exact (unit_ne y hy.symm).elim
    · rw [NormedSpace.normalize_smul_of_pos hp, nr] at hy
      exact (hne (Subtype.ext hy)).elim
  have ker : Setoid.ker ⇑f = antipodal := by
    apply Setoid.ext
    intro x y
    change f x = f y ↔ x = y ∨ (y : E) = -(x : E)
    constructor
    · intro he
      exact or_iff_not_imp_left.mpr (fun hn => pair x y hn he)
    · rintro (rfl | hy)
      · rfl
      obtain ⟨z, hz, he⟩ := many (r x)
      obtain ⟨w, rfl⟩ := sr z
      have hw := pair x w (fun e => hz (congrArg r e)) he
      have e : y = w := Subtype.ext (hy.trans hw.symm)
      rw [e]
      exact he
  have q : Topology.IsQuotientMap ⇑f :=
    Topology.IsQuotientMap.of_surjective_continuous (sp.comp sr) f.continuous
  rw [← ker]
  exact ⟨q.homeomorph.symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_257489.main := by
  intro M _ _ _ _ h
  exact identify _ h
