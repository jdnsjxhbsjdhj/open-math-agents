import OMAStatements.S_mo_357565
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace OMA.S_mo_357565

private lemma simplyConnected_of_push
    {M : Type} [TopologicalSpace M] [SimplyConnectedSpace M]
    (U : Set M)
    (hPush : ∀ K : Set M, IsCompact K →
      ∃ H : C(unitInterval × M, M),
        (∀ x, H (0, x) = x) ∧
        (∀ x ∈ K, H (1, x) ∈ U) ∧
        (∀ t : unitInterval, ∀ x ∈ K ∩ U, H (t, x) ∈ U))
    (hUne : U.Nonempty) :
    SimplyConnectedSpace U := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨?_, ?_⟩
  · obtain ⟨u₀, hu₀⟩ := hUne
    refine ⟨⟨⟨u₀, hu₀⟩⟩, fun x y => ?_⟩
    let γ : Path x.1 y.1 := PathConnectedSpace.somePath x.1 y.1
    obtain ⟨H, hH0, hH1, hHU⟩ := hPush (Set.range γ) (isCompact_range γ.continuous)
    have hxK : x.1 ∈ Set.range γ := ⟨0, γ.source⟩
    have hyK : y.1 ∈ Set.range γ := ⟨1, γ.target⟩
    let ux : U := ⟨H (1, x.1), hH1 x.1 hxK⟩
    let uy : U := ⟨H (1, y.1), hH1 y.1 hyK⟩
    let p₁ : Path x ux :=
      { toFun := fun t => ⟨H (t, x.1), hHU t x.1 ⟨hxK, x.2⟩⟩
        continuous_toFun := Continuous.subtype_mk
          (H.continuous.comp (continuous_id.prodMk continuous_const)) _
        source' := Subtype.ext (hH0 x.1)
        target' := rfl }
    let p₂ : Path ux uy :=
      { toFun := fun t => ⟨H (1, γ t), hH1 (γ t) ⟨t, rfl⟩⟩
        continuous_toFun := Continuous.subtype_mk
          (H.continuous.comp (continuous_const.prodMk γ.continuous)) _
        source' := Subtype.ext (congrArg (fun m => H (1, m)) γ.source)
        target' := Subtype.ext (congrArg (fun m => H (1, m)) γ.target) }
    let p₃ : Path y uy :=
      { toFun := fun t => ⟨H (t, y.1), hHU t y.1 ⟨hyK, y.2⟩⟩
        continuous_toFun := Continuous.subtype_mk
          (H.continuous.comp (continuous_id.prodMk continuous_const)) _
        source' := Subtype.ext (hH0 y.1)
        target' := rfl }
    exact ⟨(p₁.trans p₂).trans p₃.symm⟩
  · intro x p
    let pM : Path x.1 x.1 := p.map continuous_subtype_val
    obtain ⟨G⟩ := SimplyConnectedSpace.paths_homotopic pM (Path.refl x.1)
    obtain ⟨H, hH0, hH1, hHU⟩ := hPush (Set.range G) (isCompact_range G.continuous)
    have hpK : ∀ t : unitInterval, (p t).1 ∈ Set.range G := fun t => ⟨(0, t), by simp [pM]⟩
    have hxK : x.1 ∈ Set.range G := by simpa [p.source] using hpK 0
    let y : U := ⟨H (1, x.1), hH1 x.1 hxK⟩
    let α : Path x y :=
      { toFun := fun s => ⟨H (s, x.1), hHU s x.1 ⟨hxK, x.2⟩⟩
        continuous_toFun := Continuous.subtype_mk
          (H.continuous.comp (continuous_id.prodMk continuous_const)) _
        source' := Subtype.ext (hH0 x.1)
        target' := rfl }
    let q : Path y y :=
      { toFun := fun t => ⟨H (1, (p t).1), hH1 (p t).1 (hpK t)⟩
        continuous_toFun := Continuous.subtype_mk
          (H.continuous.comp (continuous_const.prodMk
            (continuous_subtype_val.comp p.continuous))) _
        source' := Subtype.ext (congrArg (fun m => H (1, m)) (congrArg Subtype.val p.source))
        target' := Subtype.ext (congrArg (fun m => H (1, m)) (congrArg Subtype.val p.target)) }
    have hq : Path.Homotopic q (Path.refl y) := ⟨{
      toFun := fun st => ⟨H (1, G st), hH1 (G st) ⟨st, rfl⟩⟩
      continuous_toFun := Continuous.subtype_mk
        (H.continuous.comp (continuous_const.prodMk G.continuous)) _
      map_zero_left := fun t => Subtype.ext (by simp [q, pM])
      map_one_left := fun t => Subtype.ext (by simp [y])
      prop' := fun s t ht => by
        rcases ht with rfl | ht
        · exact Subtype.ext (by simp [q])
        · rw [Set.mem_singleton_iff] at ht
          subst ht
          exact Subtype.ext (by simp [q])
    }⟩
    let Φ : ContinuousMap.Homotopy p.toContinuousMap q.toContinuousMap :=
      { toFun := fun st => ⟨H (st.1, (p st.2).1), hHU st.1 (p st.2).1 ⟨hpK st.2, (p st.2).2⟩⟩
        continuous_toFun := Continuous.subtype_mk
          (H.continuous.comp (continuous_fst.prodMk
            (continuous_subtype_val.comp (p.continuous.comp continuous_snd)))) _
        map_zero_left := fun t => Subtype.ext (hH0 (p t).1)
        map_one_left := fun _ => Subtype.ext rfl }
    let idPath : Path (0 : unitInterval) 1 :=
      { toFun := id
        continuous_toFun := continuous_id
        source' := rfl
        target' := rfl }
    obtain ⟨Hsq⟩ := Path.Homotopic.map_trans_evalAt Φ idPath
    have hpa : Path.Homotopic (p.trans α) (α.trans q) := by
      refine ⟨(Hsq.pathCast p.source.symm q.target.symm).cast ?_ ?_⟩
      · apply Path.ext
        funext t
        simp only [Path.cast_coe, Path.trans_apply, Path.map_coe,
          ContinuousMap.Homotopy.evalAt_apply, Function.comp_apply]
        split_ifs
        · rfl
        · exact Subtype.ext (congrArg (fun m => H (_, m)) (congrArg Subtype.val p.target))
      · apply Path.ext
        funext t
        simp only [Path.cast_coe, Path.trans_apply, Path.map_coe,
          ContinuousMap.Homotopy.evalAt_apply, Function.comp_apply]
        split_ifs
        · exact Subtype.ext (congrArg (fun m => H (_, m)) (congrArg Subtype.val p.source))
        · rfl
    rw [← Path.Homotopic.Quotient.eq]
    have hpa' :
        Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk p)
          (Path.Homotopic.Quotient.mk α) =
        Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk α)
          (Path.Homotopic.Quotient.mk q) := by
      simpa only [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq] using hpa
    have hq' : Path.Homotopic.Quotient.mk q = Path.Homotopic.Quotient.refl y :=
      Path.Homotopic.Quotient.eq.mpr hq
    calc Path.Homotopic.Quotient.mk p
      _ = Path.Homotopic.Quotient.trans
            (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk p)
              (Path.Homotopic.Quotient.mk α))
            (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk α)) := by
          rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
            Path.Homotopic.Quotient.trans_refl]
      _ = Path.Homotopic.Quotient.trans
            (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk α)
              (Path.Homotopic.Quotient.mk q))
            (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk α)) := by rw [hpa']
      _ = Path.Homotopic.Quotient.mk (Path.refl x) := by
          rw [hq', Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm,
            Path.Homotopic.Quotient.mk_refl]

private lemma not_conformal_complex
    {M : Type} [TopologicalSpace M] [T2Space M]
    (U : Set M)
    {r : ℝ} (hr : 0 < r) (φ : ℂ → M)
    (hφ_cont : ContinuousOn φ (closedHalfDisk r))
    (hφ_int : ∀ z ∈ openHalfDisk r, φ z ∈ U)
    (hφ_bdy : ∀ z ∈ closedHalfDisk r, z.im = 0 → φ z ∉ U) :
    ¬ ∃ (f : U ≃ₜ ℂ) (g : ℂ → ℂ),
      DifferentiableOn ℂ g (openHalfDisk r) ∧
      ∀ (z : ℂ) (hz : z ∈ openHalfDisk r), g z = f ⟨φ z, hφ_int z hz⟩ := by
  rintro ⟨f, g, hg_diff, hg_eq⟩
  let C : ℝ → Set M := fun R => Subtype.val '' (f.symm '' Metric.closedBall (0 : ℂ) R)
  have hC_closed : ∀ R : ℝ, IsClosed (C R) := fun R =>
    (((isCompact_closedBall (0 : ℂ) R).image f.symm.continuous).image
      continuous_subtype_val).isClosed
  have hC_sub : ∀ R : ℝ, C R ⊆ U := by
    intro R m hm
    rcases hm with ⟨u, _, rfl⟩
    exact u.2
  have hgt_of_not_mem : ∀ (R : ℝ) (z : ℂ) (hz : z ∈ openHalfDisk r), φ z ∉ C R → R < ‖g z‖ := by
    intro R z hz hnot
    by_contra hle
    push Not at hle
    have hball : g z ∈ Metric.closedBall (0 : ℂ) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hle
    have hmem : φ z ∈ C R := by
      refine ⟨⟨φ z, hφ_int z hz⟩, ⟨g z, hball, ?_⟩, rfl⟩
      rw [hg_eq z hz, f.symm_apply_apply]
    exact hnot hmem
  have h0_chd : (0 : ℂ) ∈ closedHalfDisk r := by
    simp [closedHalfDisk, hr.le]
  have h0_notC1 : φ 0 ∉ C 1 := fun h => hφ_bdy 0 h0_chd (by simp) (hC_sub 1 h)
  have hnhds1 : φ ⁻¹' (C 1)ᶜ ∈ nhdsWithin (0 : ℂ) (closedHalfDisk r) :=
    (hφ_cont 0 h0_chd).preimage_mem_nhdsWithin ((hC_closed 1).isOpen_compl.mem_nhds h0_notC1)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hnhds1
  let b : ℝ := min (δ / 3) (r / 3)
  have hb_pos : 0 < b := lt_min (by linarith) (by linarith)
  have hb_lt_δ : 2 * b < δ := by
    have : b ≤ δ / 3 := min_le_left _ _
    linarith
  have hb_lt_r : 2 * b < r := by
    have : b ≤ r / 3 := min_le_right _ _
    linarith
  let V : Set ℂ := {z : ℂ | |z.re| < b ∧ 0 < z.im ∧ z.im < b}
  let K : Set ℂ := {z : ℂ | |z.re| ≤ b ∧ 0 ≤ z.im ∧ z.im ≤ b}
  have hV_open : IsOpen V := by
    have h1 : IsOpen {z : ℂ | |z.re| < b} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
    have h2 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have h3 : IsOpen {z : ℂ | z.im < b} := isOpen_lt Complex.continuous_im continuous_const
    exact h1.inter (h2.inter h3)
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {z : ℂ | |z.re| ≤ b} :=
      isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const
    have h2 : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
    have h3 : IsClosed {z : ℂ | z.im ≤ b} := isClosed_le Complex.continuous_im continuous_const
    exact h1.inter (h2.inter h3)
  have hVK : V ⊆ K := fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  have hcl_sub : closure V ⊆ K := hK_closed.closure_subset_iff.mpr hVK
  have hfr_sub : frontier V ⊆ K \ V := fun z hz =>
    ⟨hcl_sub hz.1, fun hv => hz.2 (hV_open.interior_eq.symm ▸ hv)⟩
  have hnorm_K : ∀ z ∈ K, ‖z‖ ≤ 2 * b := by
    intro z hz
    have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    have h2 : |z.im| = z.im := abs_of_nonneg hz.2.1
    linarith [hz.1, hz.2.2]
  have hV_bdd : Bornology.IsBounded V :=
    Metric.isBounded_closedBall.subset (fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hnorm_K z (hVK hz))
  have hK_chd : K ⊆ closedHalfDisk r := fun z hz =>
    ⟨(hnorm_K z hz).trans hb_lt_r.le, hz.2.1⟩
  have hK_ohd : ∀ z ∈ K, 0 < z.im → z ∈ openHalfDisk r := fun z hz him =>
    ⟨(hnorm_K z hz).trans_lt hb_lt_r, him⟩
  have hK_gt1 : ∀ z ∈ K, 0 < z.im → 1 < ‖g z‖ := by
    intro z hz him
    have hz_ball : z ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (hnorm_K z hz).trans_lt hb_lt_δ
    have hnot : φ z ∉ C 1 := hδ ⟨hz_ball, hK_chd hz⟩
    exact hgt_of_not_mem 1 z (hK_ohd z hz him) hnot
  let h : ℂ → ℂ := fun z => if 0 < z.im then (g z)⁻¹ else 0
  have hh_norm_le : ∀ z ∈ K, ‖h z‖ ≤ 1 := by
    intro z hz
    by_cases him : 0 < z.im
    · simp only [h, if_pos him, norm_inv]
      exact inv_le_one_of_one_le₀ (hK_gt1 z hz him).le
    · simp [h, if_neg him]
  have hh_diff : DifferentiableOn ℂ h V := by
    have hinv : DifferentiableOn ℂ (fun z => (g z)⁻¹) V :=
      (hg_diff.mono (fun z hz => hK_ohd z (hVK hz) hz.2.1)).inv fun z hz => by
        have h1 : 1 < ‖g z‖ := hK_gt1 z (hVK hz) hz.2.1
        intro h0
        rw [h0, norm_zero] at h1
        linarith
    exact hinv.congr (fun z hz => if_pos hz.2.1)
  have hh_cont : ContinuousOn h K := by
    intro z₀ hz₀
    rcases lt_or_eq_of_le hz₀.2.1 with him | him
    · have hohd_open : IsOpen (openHalfDisk r) :=
        (isOpen_lt continuous_norm continuous_const).inter
          (isOpen_lt continuous_const Complex.continuous_im)
      have hz₀_ohd : z₀ ∈ openHalfDisk r := hK_ohd z₀ hz₀ him
      have hg_at : DifferentiableAt ℂ g z₀ :=
        (hg_diff z₀ hz₀_ohd).differentiableAt (hohd_open.mem_nhds hz₀_ohd)
      have hgz₀_ne : g z₀ ≠ 0 := by
        have h1 : 1 < ‖g z₀‖ := hK_gt1 z₀ hz₀ him
        intro h0
        rw [h0, norm_zero] at h1
        linarith
      have hinv_at : ContinuousAt (fun z => (g z)⁻¹) z₀ :=
        hg_at.continuousAt.inv₀ hgz₀_ne
      have heq : (fun z => (g z)⁻¹) =ᶠ[nhds z₀] h := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds him] with z hz
        simp [h, hz]
      exact (hinv_at.congr heq).continuousWithinAt
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hz₀_im : z₀.im = 0 := him.symm
      have hhz₀ : h z₀ = 0 := by simp [h, hz₀_im]
      have hR_pos : 0 < ε⁻¹ := inv_pos.mpr hε
      have hz₀_notCR : φ z₀ ∉ C ε⁻¹ :=
        fun hm => hφ_bdy z₀ (hK_chd hz₀) hz₀_im (hC_sub ε⁻¹ hm)
      have hnhdsR : φ ⁻¹' (C ε⁻¹)ᶜ ∈ nhdsWithin z₀ (closedHalfDisk r) :=
        (hφ_cont z₀ (hK_chd hz₀)).preimage_mem_nhdsWithin
          ((hC_closed ε⁻¹).isOpen_compl.mem_nhds hz₀_notCR)
      obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhdsWithin_iff.mp hnhdsR
      refine ⟨η, hη_pos, fun z hz hdist => ?_⟩
      rw [hhz₀, dist_zero_right]
      by_cases hzim : 0 < z.im
      · simp only [h, if_pos hzim, norm_inv]
        have hgt : ε⁻¹ < ‖g z‖ :=
          hgt_of_not_mem ε⁻¹ z (hK_ohd z hz hzim) (hη ⟨hdist, hK_chd hz⟩)
        have hinv_lt : ‖g z‖⁻¹ < (ε⁻¹)⁻¹ := inv_strictAnti₀ hR_pos hgt
        simpa using hinv_lt
      · simpa [h, if_neg hzim] using hε
  let w : ℂ → ℂ := fun z => z + ((b / 4 : ℝ) : ℂ) * Complex.I
  have hw_ne : ∀ z ∈ K, w z ≠ 0 := by
    intro z hz h0
    have him : (w z).im = 0 := by rw [h0]; simp
    have hpos : 0 < (w z).im := by
      simp only [w, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      linarith [hz.2.1, hb_pos]
    linarith
  let E : ℕ → ℂ → ℂ := fun n z =>
    Complex.exp ((n : ℂ) * (Complex.I / w z - ((1 / b : ℝ) : ℂ)))
  let F : ℕ → ℂ → ℂ := fun n z => h z * E n z
  have hE_norm : ∀ (n : ℕ) (z : ℂ),
      ‖E n z‖ = Real.exp ((n : ℝ) * ((z.im + b / 4) / (z.re ^ 2 + (z.im + b / 4) ^ 2) - 1 / b)) := by
    intro n z
    rw [Complex.norm_exp]
    congr 1
    have hre_div : (Complex.I / w z).re = (z.im + b / 4) / (z.re ^ 2 + (z.im + b / 4) ^ 2) := by
      rw [Complex.div_re]
      simp only [w, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero,
        Complex.normSq_apply]
      ring
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.ofReal_re, hre_div]
  have hF_bound : ∀ n : ℕ, ‖F n (((b / 4 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
    intro n
    have hE_diff : DifferentiableOn ℂ (E n) V := by
      have hw_diff : DifferentiableOn ℂ w V :=
        differentiableOn_id.add (differentiableOn_const _)
      have hdiv : DifferentiableOn ℂ (fun z => Complex.I / w z) V :=
        (differentiableOn_const _).div hw_diff (fun z hz => hw_ne z (hVK hz))
      exact ((differentiableOn_const _).mul (hdiv.sub (differentiableOn_const _))).cexp
    have hE_cont : ContinuousOn (E n) K := by
      have hw_cont : ContinuousOn w K := continuousOn_id.add continuousOn_const
      have hdiv : ContinuousOn (fun z => Complex.I / w z) K :=
        continuousOn_const.div hw_cont hw_ne
      exact Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hdiv.sub continuousOn_const))
    have hF_dc : DiffContOnCl ℂ (F n) V :=
      ⟨hh_diff.mul hE_diff, (hh_cont.mul hE_cont).mono hcl_sub⟩
    have hF_fr : ∀ z ∈ frontier V, ‖F n z‖ ≤ 1 := by
      intro z hz
      have ⟨hzK, hz_notV⟩ := hfr_sub hz
      have hcases : |z.re| = b ∨ z.im = 0 ∨ z.im = b := by
        by_contra hnone
        push Not at hnone
        exact hz_notV ⟨lt_of_le_of_ne hzK.1 hnone.1,
          lt_of_le_of_ne hzK.2.1 (Ne.symm hnone.2.1),
          lt_of_le_of_ne hzK.2.2 hnone.2.2⟩
      rcases hcases with hre | him0 | himb
      · have hle : (z.im + b / 4) / (z.re ^ 2 + (z.im + b / 4) ^ 2) ≤ 1 / b := by
          have hzre2 : z.re ^ 2 = b ^ 2 := by
            rw [← sq_abs, hre]
          rw [hzre2]
          have hpos_den : 0 < b ^ 2 + (z.im + b / 4) ^ 2 := by positivity
          rw [div_le_div_iff₀ hpos_den hb_pos]
          nlinarith [sq_nonneg (b - (z.im + b / 4)), hzK.2.1]
        have hexp : ‖E n z‖ ≤ 1 := by
          rw [hE_norm n z, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr hle)
        calc ‖F n z‖ = ‖h z‖ * ‖E n z‖ := norm_mul _ _
          _ ≤ 1 * 1 := mul_le_mul (hh_norm_le z hzK) hexp (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · simp [F, h, him0]
      · have hle : (z.im + b / 4) / (z.re ^ 2 + (z.im + b / 4) ^ 2) ≤ 1 / b := by
          rw [himb]
          have hpos_den : 0 < z.re ^ 2 + (b + b / 4) ^ 2 := by positivity
          rw [div_le_div_iff₀ hpos_den hb_pos]
          nlinarith [sq_nonneg z.re]
        have hexp : ‖E n z‖ ≤ 1 := by
          rw [hE_norm n z, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr hle)
        calc ‖F n z‖ = ‖h z‖ * ‖E n z‖ := norm_mul _ _
          _ ≤ 1 * 1 := mul_le_mul (hh_norm_le z hzK) hexp (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have hz₀_V : ((b / 4 : ℝ) : ℂ) * Complex.I ∈ V := by
      simp only [V, Set.mem_ofPred_eq, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, sub_self, abs_zero, Complex.mul_im, mul_one]
      exact ⟨hb_pos, by linarith, by linarith⟩
    exact Complex.norm_le_of_forall_mem_frontier_norm_le hV_bdd hF_dc hF_fr (subset_closure hz₀_V)
  let z₀ : ℂ := ((b / 4 : ℝ) : ℂ) * Complex.I
  have hz₀_K : z₀ ∈ K := by
    simp only [K, z₀, Set.mem_ofPred_eq, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, sub_self, abs_zero, Complex.mul_im, mul_one]
    exact ⟨hb_pos.le, by linarith, by linarith⟩
  have hz₀_im : z₀.im = b / 4 := by
    simp [z₀]
  have hz₀_re : z₀.re = 0 := by
    simp [z₀]
  have hh0_pos : 0 < ‖h z₀‖ := by
    have him : 0 < z₀.im := by rw [hz₀_im]; linarith
    simp only [h, if_pos him, norm_inv, inv_pos]
    linarith [hK_gt1 z₀ hz₀_K him]
  obtain ⟨n, hn⟩ := exists_nat_gt (b / ‖h z₀‖)
  have hFn := hF_bound n
  have hEn : ‖E n z₀‖ = Real.exp ((n : ℝ) / b) := by
    rw [hE_norm n z₀, hz₀_re, hz₀_im]
    congr 1
    field_simp [hb_pos.ne']
    ring
  have h1 : ‖h z₀‖ * (1 + (n : ℝ) / b) ≤ 1 := by
    have hexp_ge : 1 + (n : ℝ) / b ≤ Real.exp ((n : ℝ) / b) := by
      linarith [Real.add_one_le_exp ((n : ℝ) / b)]
    calc ‖h z₀‖ * (1 + (n : ℝ) / b)
      _ ≤ ‖h z₀‖ * Real.exp ((n : ℝ) / b) := mul_le_mul_of_nonneg_left hexp_ge hh0_pos.le
      _ = ‖F n z₀‖ := by rw [← hEn, ← norm_mul]
      _ ≤ 1 := hFn
  have h2 : b < (n : ℝ) * ‖h z₀‖ := (div_lt_iff₀ hh0_pos).mp hn
  have h3 : 1 < ‖h z₀‖ * ((n : ℝ) / b) := by
    have hlt : 1 < (‖h z₀‖ * (n : ℝ)) / b := (one_lt_div hb_pos).mpr (by linarith)
    simpa [mul_div_assoc] using hlt
  nlinarith

end OMA.S_mo_357565

theorem OMA.solution : type_of% @OMA.S_mo_357565.main := by
  intro M _ _ _ U hPush r hr φ hφ_cont hφ_int hφ_bdy
  refine ⟨?_, OMA.S_mo_357565.not_conformal_complex U hr φ hφ_cont hφ_int hφ_bdy⟩
  have hUne : U.Nonempty := by
    refine ⟨φ (((r / 2 : ℝ) : ℂ) * Complex.I), hφ_int _ ?_⟩
    simp only [OMA.S_mo_357565.openHalfDisk, Set.mem_ofPred_eq, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, Complex.I_re, zero_mul, add_zero]
    rw [abs_of_pos (by linarith)]
    exact ⟨by linarith, by linarith⟩
  exact OMA.S_mo_357565.simplyConnected_of_push U hPush hUne
