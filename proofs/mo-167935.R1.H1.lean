import OMAReductions.R_mo_167935_R1

-- Credit: @bigdegenenergy

section

open scoped Manifold ContDiff Topology
open OMA.S_mo_167935 (Ambient)

/-- In immersion charts the inverse chart composed with the parametrization has injective
derivative. -/
private lemma localParam {n : ℕ} {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) L] [IsManifold (𝓡 n) ∞ L]
    {F : L → Ambient n} (hF : Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, Ambient n) ∞ F)
    (x : L) :
    ∃ (φ : EuclideanSpace ℝ (Fin n) → L) (p : EuclideanSpace ℝ (Fin n)),
      φ p = x ∧ DifferentiableAt ℝ (F ∘ φ) p ∧ Function.Injective (fderiv ℝ (F ∘ φ) p) := by
  let h := hF.isImmersion.isImmersionAt x
  let p := h.domChart x
  let G := F ∘ h.domChart.symm
  have hp : p ∈ h.domChart.target := h.domChart.map_source h.mem_domChart_source
  have hpx : h.domChart.symm p = x := h.domChart.left_inv h.mem_domChart_source
  have hGx : G p = F x := congrArg F hpx
  have hd := contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hp
  have hG : DifferentiableAt ℝ G p := by
    apply mdifferentiableAt_iff_differentiableAt.mp
    exact (hF.isImmersion.contMDiff.contMDiffAt (x := h.domChart.symm p)).mdifferentiableAt
      (by simp) |>.comp p (hd.mdifferentiableAt (by simp))
  have hc : DifferentiableAt ℝ h.codChart (G p) := by
    rw [hGx]
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas h.mem_codChart_source).mdifferentiableAt (by simp))
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] Ambient n :=
    h.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
  have he : h.codChart ∘ G =ᶠ[𝓝 p] B := by
    filter_upwards [h.domChart.open_target.mem_nhds hp] with y hy
    apply h.writtenInCharts
    rw [OpenPartialHomeomorph.extend_target']
    exact ⟨y, hy, rfl⟩
  have he' := (hc.hasFDerivAt.comp p hG.hasFDerivAt).congr_of_eventuallyEq he.symm
  refine ⟨h.domChart.symm, p, hpx, hG, ?_⟩
  intro a b hab
  have hB : B a = B b := by
    rw [← he'.unique B.hasFDerivAt]; exact congrArg (fderiv ℝ h.codChart (G p)) hab
  exact congrArg Prod.fst (h.equiv.injective hB)

/-- A function that is constant everywhere has zero derivative. -/
private lemma derivativeOfConstant {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V} {p : E} {D : E →L[ℝ] V}
    (hd : HasFDerivAt f D p) {c : V} (hc : ∀ y, f y = c) (v : E) : D v = 0 := by
  obtain rfl := funext hc
  simp [hd.unique (hasFDerivAt_const c p)]

private lemma tangentRank {n : ℕ} (hn : 0 < n) (z w : Fin (n + 1) → ℂ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] Ambient n) (hD : Function.Injective D)
    (hz : ∑ i, z i = -1) (hzw : ∀ i, z i * w i = 1)
    (hP : ∀ v i, D v (.inl i) * w i + z i * D v (.inr i) = 0)
    (hN : ∀ v i, (D v (.inl i)).re * (z i).re + (D v (.inl i)).im * (z i).im = 0)
    (hS : ∀ v, ∑ i, D v (.inl i) = 0)
    (hcase : (∃ i, (z i).im ≠ 0) ∨ ((∀ i, (z i).im = 0) ∧ (∀ v i, (D v (.inl i)).im = 0))) : False := by
  have hnz (i) : z i ≠ 0 := left_ne_zero_of_mul_eq_one (hzw i)
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun v i => (D v (.inl i) / z i).im
      map_add' := by intros; ext; simp [add_div]
      map_smul' := by intros; ext; simp [mul_div_assoc] }
  -- the real part of `D v (inl i) / z i` vanishes, so `D v (inl i)` is `T v i • z i` turned by `I`
  have rep (v) (i) : D v (.inl i) = T v i • z i * Complex.I := by
    have h := Complex.re_add_im (D v (.inl i) / z i)
    rw [Complex.div_re, ← add_div, hN v i, zero_div, Complex.ofReal_zero, zero_add,
      eq_div_iff (hnz i)] at h
    rw [Complex.real_smul, mul_right_comm]
    exact h.symm
  have zeroAux (v) (hv : ∀ i, D v (.inl i) = 0) : v = 0 := hD <| funext fun
    | .inl i => by simp [hv]
    | .inr i => by simpa [hv, hnz] using hP v i
  rcases hcase with ⟨i, hi⟩ | hreal
  · let A := Fintype.linearCombination ℝ z
    -- weights summing to `-1` together with the nonreal weight `z i` reach every complex number
    have hA : Function.Surjective A := fun t => by
      let a := t.im / (z i).im
      let b := a * (z i).re - t.re
      refine ⟨fun j => b + if j = i then a else 0, ?_⟩
      simp only [A, Fintype.linearCombination_apply, add_smul, Finset.sum_add_distrib,
        ← Finset.smul_sum, hz, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ]
      apply Complex.ext
      · simp [b]
      · simp [a, div_mul_cancel₀ _ hi]
    have hker (v) : T v ∈ LinearMap.ker A := by
      have h := hS v
      simp_rw [rep v, ← Finset.sum_mul, mul_eq_zero, Complex.I_ne_zero, or_false] at h
      exact LinearMap.mem_ker.2 h
    have hle := LinearMap.finrank_le_finrank_of_injective (f := T.codRestrict _ hker)
      ((injective_iff_map_eq_zero _).2 fun v hv => zeroAux v fun j => by
        simp [rep, show T v = 0 from congrArg Subtype.val hv])
    have hr := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hA] at hr
    simp at hr hle
    omega
  · have hall := fun v => zeroAux v fun i => by
      have : (z i).re ≠ 0 := fun H => hnz i (Complex.ext H (hreal.1 i))
      exact Complex.ext (by simpa [hreal.2, this] using hN v i) (hreal.2 v i)
    simpa using hall (EuclideanSpace.single ⟨0, hn⟩ 1)

theorem OMA.solution : OMA.R_mo_167935_R1.H1 := by
  intro n hn L _ _ _ ⟨x₀⟩ F hF hp hm
  obtain ⟨x, hx⟩ : ∃ x : L, (∃ i, (F x (.inl i)).im ≠ 0) ∨ ∀ y i, (F y (.inl i)).im = 0 := by
    by_contra! h
    obtain ⟨y, i, e⟩ := (h x₀).2
    exact e ((h y).1 i)
  obtain ⟨φ, p, rfl, hd, hinj⟩ := localParam hF x
  have hj := hasFDerivAt_pi'.1 hd.hasFDerivAt
  apply tangentRank hn _ _ _ hinj (eq_neg_of_add_eq_zero_right (hp (φ p)).2) (hp (φ p)).1
  · intro v i
    simpa [mul_comm, add_comm] using
      derivativeOfConstant ((hj (.inl i)).mul (hj (.inr i))) (fun y => (hp (φ y)).1 i) v
  · intro v i
    have := derivativeOfConstant (hj (.inl i)).norm_sq
      (fun y => congrArg (· ^ 2) (hm i (φ y) (φ p))) v
    simp at this
    linarith
  · intro v
    simpa using derivativeOfConstant ((HasFDerivAt.fun_sum fun i _ => hj (.inl i)).const_add 1)
      (fun y => (hp (φ y)).2) v
  · refine hx.imp id fun hr => ⟨hr _, fun v i => ?_⟩
    simpa using derivativeOfConstant (Complex.imCLM.hasFDerivAt.comp p (hj (.inl i)))
      (fun y => hr (φ y) i) v

end
