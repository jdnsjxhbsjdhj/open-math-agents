import OMAStatements.S_mo_331913
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open OMA.S_mo_331913

namespace OMA.P_mo_331913

lemma zero_fibre (n : ℕ) (fam : Family n) (y : fam.Y.X) : fam.π y = 0 := by
  by_contra hy
  have hc : IsCompact (Set.univ : Set fam.Y.X) := by
    have h := fam.properπ.isCompact_preimage (isCompact_closedBall (0 : ℂ) 1)
    rw [show fam.π ⁻¹' Metric.closedBall (0 : ℂ) 1 = Set.univ from
      Set.eq_univ_of_forall fun x => Metric.ball_subset_closedBall (fam.disk x)] at h
    exact h
  obtain ⟨x, -, hx⟩ := hc.exists_isMaxOn ⟨y, Set.mem_univ _⟩
    (continuous_norm.comp fam.properπ.continuous).continuousOn
  have hxmax (w : fam.Y.X) : ‖fam.π w‖ ≤ ‖fam.π x‖ := hx (Set.mem_univ w)
  have hx0 : fam.π x ≠ 0 := by
    intro he
    have := hxmax y
    rw [he, norm_zero] at this
    exact hy (norm_le_zero_iff.mp this)
  obtain ⟨i, hxi, -, W, hW, hxW, hF, G, hG, hEq, hD⟩ := fam.submersion x hx0
  let z := (fam.Y.e i ⟨x, hxi⟩).1
  have hzV : z ∈ fam.Y.V i := (fam.Y.e i ⟨x, hxi⟩).2.1
  have hGz : G z = fam.π x := (hEq x hxi hxW).symm
  have hbound (w) (hw : w ∈ W ∩ fam.Y.V i) : ‖G w‖ ≤ ‖G z‖ := by
    let q : {v // v ∈ fam.Y.V i ∧ fam.Y.F i v = 0} := ⟨w, hw.2, hF w hw.1 hw.2⟩
    let a := (fam.Y.e i).symm q
    have ha : (fam.Y.e i a).1 = w := congrArg Subtype.val ((fam.Y.e i).apply_symm_apply q)
    have he := hEq a.val a.property (ha ▸ hw.1)
    change _ = G (fam.Y.e i a).1 at he
    rw [ha] at he
    rw [← he, hGz]
    exact hxmax a.val
  let L : ℂ →L[ℝ] ℝ := (G z).re • Complex.reCLM + (G z).im • Complex.imCLM
  have hL (w : ℂ) : L w = (star (G z) * w).re := by
    simp [L, Complex.mul_re]
  have hLz : L (G z) = ‖G z‖ * ‖G z‖ := by
    rw [hL, ← pow_two, ← Complex.normSq_eq_norm_sq]
    simp [Complex.mul_re, Complex.normSq_apply]
  have hmax : IsLocalMax (L ∘ G) z := by
    filter_upwards [(hW.inter (fam.Y.openV i)).mem_nhds ⟨hxW, hzV⟩] with w hw
    change L (G w) ≤ L (G z)
    rw [hLz, hL]
    calc
      _ ≤ ‖star (G z) * G w‖ := Complex.re_le_norm _
      _ = ‖G z‖ * ‖G w‖ := by rw [norm_mul, norm_star]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbound w hw) (norm_nonneg _)
  have hd := ((hG.differentiableAt (hW.mem_nhds hxW)).hasFDerivAt.restrictScalars ℝ)
  have hzD : L.comp ((fderiv ℂ G z).restrictScalars ℝ) = 0 :=
    (L.hasFDerivAt.comp z hd).fderiv.symm.trans hmax.fderiv_eq_zero
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℂ G z v ≠ 0 := by
    by_contra! h
    exact hD (ContinuousLinearMap.ext fun v => h v)
  let a := G z / fderiv ℂ G z v
  have hm : fderiv ℂ G z (a • v) = G z := by
    rw [map_smul]
    change a * _ = _
    exact div_mul_cancel₀ _ hv
  have he := congrArg (fun D : (Fin (fam.Y.N i) → ℂ) →L[ℝ] ℝ => D (a • v)) hzD
  change L (fderiv ℂ G z (a • v)) = 0 at he
  rw [hm, hLz] at he
  exact (mul_ne_zero (norm_ne_zero_iff.mpr (hGz ▸ hx0))
    (norm_ne_zero_iff.mpr (hGz ▸ hx0))) he

end OMA.P_mo_331913

theorem OMA.solution : type_of% @OMA.S_mo_331913.main := by
  let E := Fin 0 → ℂ
  have hc : IsClosedComplexManifold 0 E := by
    letI : Finite E := Finite.of_subsingleton
    exact ⟨inferInstance, ⟨0⟩, inferInstance⟩
  have hk : IsKahler 0 E := by
    refine ⟨E, fun x => (chartAt E x).source, chartAt E, fun _ _ => 0,
      fun x => (chartAt E x).open_source, fun x => ⟨x, mem_chart_source E x⟩,
      chart_mem_atlas E, fun _ => Set.Subset.rfl, ?_, ?_⟩
    · intro i
      refine ⟨contDiffOn_const, ?_⟩
      intro z hz v hv
      exact (hv (Subsingleton.elim v 0)).elim
    · intro i j x hx hy v
      have h0 (f : E → ℝ) (z w : E) : hess f z w = 0 :=
        (iteratedFDeriv ℝ 2 f z).map_coord_zero (0 : Fin 2) (Subsingleton.elim _ _)
      simp only [h0, add_zero]
  have hn : ¬ DeformableToProjective 0 E := by
    rintro ⟨fam, t, ht, -, -, h, -, -⟩
    exact ht ((h 0).property.symm.trans (OMA.P_mo_331913.zero_fibre 0 fam (h 0).val))
  refine ⟨fun sys => ⟨0, E, inferInstance, inferInstance, hc, ?_, hn⟩,
    ⟨0, E, inferInstance, inferInstance, hc, hk, hn⟩⟩
  exact ⟨sys.kahlerSymmetry 0 E hc hk, sys.kahlerDegeneration 0 E hc hk⟩
