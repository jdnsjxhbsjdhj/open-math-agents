import OMAStatements.S_mo_37524

open OMA.S_mo_37524 Topology

namespace W37524

lemma openCase (k m : ℕ) (F : FrameField (k + m) k)
    (hF : IsOpen {q : (Fin (k + m) → ℝ) × (Fin k → Fin (k + m) → ℝ) | q.2 ∈ F q.1})
    (x₀ : Fin (k + m) → ℝ) (v : Fin k → Fin (k + m) → ℝ) (hv : v ∈ F x₀) (hi : LinearIndependent ℝ v) :
    ∃ U ∈ 𝓝 x₀, ∃ Φ : (Fin k → ℝ) × (Fin m → ℝ) ≃ₜ (Fin (k + m) → ℝ),
        ContDiff ℝ ⊤ Φ ∧ ContDiff ℝ ⊤ Φ.symm ∧
        ∀ s t, Φ (s, t) ∈ U → TangentAt F (fun s' => Φ (s', t)) s := by
  obtain ⟨W', hW⟩ := Submodule.exists_isCompl (Submodule.span ℝ (Set.range v))
  have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = k := by
    rw [finrank_span_eq_card hi, Fintype.card_fin]
  have h2 : Module.finrank ℝ W' = m := by
    have := Submodule.finrank_add_eq_of_isCompl hW
    rw [h1, Module.finrank_fin_fun] at this
    omega
  let e1 : (Fin k → ℝ) ≃ₗ[ℝ] Submodule.span ℝ (Set.range v) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [h1, Module.finrank_fin_fun])
  let e2 : (Fin m → ℝ) ≃ₗ[ℝ] W' := LinearEquiv.ofFinrankEq _ _ (by rw [h2, Module.finrank_fin_fun])
  let A : ((Fin k → ℝ) × (Fin m → ℝ)) ≃L[ℝ] (Fin (k + m) → ℝ) :=
    ((e1.prodCongr e2).trans (Submodule.prodEquivOfIsCompl _ _ hW)).toContinuousLinearEquiv
  have hA : ∀ s t, A (s, t) = (e1 s : Fin (k + m) → ℝ) + (e2 t : Fin (k + m) → ℝ) := fun _ _ => rfl
  refine ⟨{x | v ∈ F x}, ?_, A.toHomeomorph, A.contDiff, A.symm.contDiff, ?_⟩
  · have hc : Continuous fun x : Fin (k + m) → ℝ => (x, v) := by fun_prop
    exact (hF.preimage hc).mem_nhds hv
  · intro s t hU
    let B : (Fin k → ℝ) →L[ℝ] (Fin (k + m) → ℝ) :=
      LinearMap.toContinuousLinearMap ((Submodule.span ℝ (Set.range v)).subtype ∘ₗ e1.toLinearMap)
    have hB : ∀ s, B s = (e1 s : Fin (k + m) → ℝ) := fun _ => rfl
    have hd : HasFDerivAt (fun s' => A.toHomeomorph (s', t)) B s := by
      have : (fun s' => A.toHomeomorph (s', t)) = fun s' => B s' + (e2 t : Fin (k + m) → ℝ) := by
        funext s'; exact hA s' t
      rw [this]
      exact B.hasFDerivAt.add_const _
    refine ⟨hd.differentiableAt, ?_, v, hU, ?_⟩
    · rw [hd.fderiv]
      intro a b hab
      rw [hB, hB] at hab
      exact e1.injective (Subtype.ext hab)
    · rw [hd.fderiv]
      ext x
      constructor
      · rintro ⟨a, rfl⟩; exact (e1 a).2
      · intro hx
        exact ⟨e1.symm ⟨x, hx⟩, by change B _ = x; rw [hB, LinearEquiv.apply_symm_apply]⟩

lemma param (e : ℝ) (p : Fin 3 → ℝ) : thick e p =
    (fun q : ℝ × ℝ => (![![1, 0, q.1], ![0, 1, p 0 + q.2]] : Fin 2 → Fin 3 → ℝ)) ''
      (Set.Icc (-e) e ×ˢ Set.Icc (-e) e) := by
  ext v
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨(a, b), ⟨abs_le.1 ha, abs_le.1 hb⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, b, abs_le.2 ha, abs_le.2 hb, rfl⟩

lemma compact (e : ℝ) (p : Fin 3 → ℝ) : IsCompact (thick e p) := by
  rw [param]
  refine (isCompact_Icc.prod isCompact_Icc).image ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma convex (e : ℝ) (p : Fin 3 → ℝ) : Convex ℝ (thick e p) := by
  rintro _ ⟨a, b, ha, hb, rfl⟩ _ ⟨a', b', ha', hb', rfl⟩ s t hs ht hst
  rw [abs_le] at ha hb ha' hb'
  refine ⟨s * a + t * a', s * b + t * b', abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · funext i j
    fin_cases i <;> fin_cases j <;> simp
    · exact hst
    · exact hst
    · linear_combination p 0 * hst

/-- The two directions. -/
def d0 : Fin 2 → ℝ := ![1, 0]
def d1 : Fin 2 → ℝ := ![0, 1]

/-- Slopes of a tangent graph. -/
lemma slopes {e : ℝ} {h : (Fin 2 → ℝ) → ℝ} {s : Fin 2 → ℝ} (H : TangentAt (thick e) (graph h) s) :
    DifferentiableAt ℝ h s ∧ |fderiv ℝ h s d0| ≤ e ∧ |fderiv ℝ h s d1 - s 0| ≤ e := by
  obtain ⟨hd, -, v, ⟨a, b, ha, hb, rfl⟩, hr⟩ := H
  have hh : DifferentiableAt ℝ h s := (differentiableAt_pi.1 hd) 2
  have hval : ∀ w, fderiv ℝ (graph h) s w = ![w 0, w 1, fderiv ℝ h s w] := by
    have : HasFDerivAt (graph h) (ContinuousLinearMap.pi
        ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, fderiv ℝ h s]) s := by
      rw [hasFDerivAt_pi']
      intro i
      fin_cases i
      · exact hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) s
      · exact hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) s
      · exact hh.hasFDerivAt
    intro w
    rw [this.fderiv]
    funext i
    fin_cases i <;> rfl
  have key : ∀ w, ∃ x y : ℝ, x • ![1, 0, a] + y • ![0, 1, s 0 + b] = ![w 0, w 1, fderiv ℝ h s w] := by
    intro w
    have h1 : fderiv ℝ (graph h) s w ∈ LinearMap.range (fderiv ℝ (graph h) s).toLinearMap := ⟨w, rfl⟩
    rw [hr, hval] at h1
    have h2 : Set.range (![![1, 0, a], ![0, 1, graph h s 0 + b]] : Fin 2 → Fin 3 → ℝ) =
        {![1, 0, a], ![0, 1, s 0 + b]} := by
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
      rfl
    rw [h2] at h1
    exact Submodule.mem_span_pair.1 h1
  refine ⟨hh, ?_, ?_⟩
  · obtain ⟨x, y, hxy⟩ := key d0
    have e0 := congrFun hxy 0
    have e1 := congrFun hxy 1
    have e2 := congrFun hxy 2
    simp [d0] at e0 e1 e2
    subst e0 e1
    simp at e2
    change |fderiv ℝ h s ![1, 0]| ≤ e
    rw [← e2]; exact ha
  · obtain ⟨x, y, hxy⟩ := key d1
    have e0 := congrFun hxy 0
    have e1 := congrFun hxy 1
    have e2 := congrFun hxy 2
    simp [d1] at e0 e1 e2
    subst e0 e1
    simp at e2
    change |fderiv ℝ h s ![0, 1] - s 0| ≤ e
    rw [← e2, add_sub_cancel_left]; exact hb

lemma dx {h : (Fin 2 → ℝ) → ℝ} {x y : ℝ} (hh : DifferentiableAt ℝ h ![x, y]) :
    HasDerivAt (fun t => h ![t, y]) (fderiv ℝ h ![x, y] d0) x := by
  have h1 : HasDerivAt (fun t : ℝ => (![t, y] : Fin 2 → ℝ)) d0 x := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_id x
    · exact hasDerivAt_const x y
  exact hh.hasFDerivAt.comp_hasDerivAt x h1

lemma dy {h : (Fin 2 → ℝ) → ℝ} {x y : ℝ} (hh : DifferentiableAt ℝ h ![x, y]) :
    HasDerivAt (fun t => h ![x, t]) (fderiv ℝ h ![x, y] d1) y := by
  have h1 : HasDerivAt (fun t : ℝ => (![x, t] : Fin 2 → ℝ)) d1 y := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_const y x
    · exact hasDerivAt_id y
  exact hh.hasFDerivAt.comp_hasDerivAt y h1

lemma obstruct {e R : ℝ} (hR : 0 < R) (h : (Fin 2 → ℝ) → ℝ)
    (H : ∀ s ∈ square R, TangentAt (thick e) (graph h) s) : R ≤ 4 * e := by
  by_contra hc
  push Not at hc
  obtain ⟨r, hr1, hr2⟩ : ∃ r, max (2 * e) 0 < r ∧ r < R / 2 :=
    exists_between (max_lt (by linarith) (by linarith))
  have hr0 : 0 < r := (le_max_right _ _).trans_lt hr1
  have hre : 2 * e < r := (le_max_left _ _).trans_lt hr1
  have K : ∀ x ∈ Set.Icc (-r) r, ∀ y ∈ Set.Icc (-r) r, DifferentiableAt ℝ h ![x, y] ∧
      |fderiv ℝ h ![x, y] d0| ≤ e ∧ |fderiv ℝ h ![x, y] d1 - x| ≤ e := fun x hx y hy =>
    slopes (H _ ⟨(abs_le.2 hx).trans_lt hr2, (abs_le.2 hy).trans_lt hr2⟩)
  have mr : r ∈ Set.Icc (-r) r := ⟨by linarith, le_rfl⟩
  have mr' : -r ∈ Set.Icc (-r) r := ⟨le_rfl, by linarith⟩
  have hx1 : ∀ y ∈ Set.Icc (-r) r, |h ![r, y] - h ![-r, y]| ≤ e * (2 * r) := by
    intro y hy
    have := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => h ![t, y]) (C := e)
      (fun x hx => (dx (K x hx y hy).1).hasDerivWithinAt) (fun x hx => (K x hx y hy).2.1) mr' mr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ r - -r)] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hg : ∀ y ∈ Set.Icc (-r) r, HasDerivAt (fun t => h ![r, t] - h ![-r, t])
      (fderiv ℝ h ![r, y] d1 - fderiv ℝ h ![-r, y] d1) y := fun y hy =>
    (dy (K r mr y hy).1).sub (dy (K (-r) mr' y hy).1)
  have hm := (convex_Icc (-r) r).mul_sub_le_image_sub_of_le_deriv
    (f := fun t => h ![r, t] - h ![-r, t]) (C := 2 * r - 2 * e)
    (fun y hy => (hg y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hg y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      have hy' := interior_subset hy
      rw [(hg y hy').deriv]
      have h1 := abs_le.1 (K r mr y hy').2.2
      have h2 := abs_le.1 (K (-r) mr' y hy').2.2
      linarith [h1.1, h2.2]) (-r) mr' r mr (by linarith)
  have b1 := abs_le.1 (hx1 r mr)
  have b2 := abs_le.1 (hx1 (-r) mr')
  nlinarith [b1.2, b2.1]

/-- The explicit leaves. -/
noncomputable def hh (c : ℝ) : (Fin 2 → ℝ) → ℝ := fun s => s 0 * s 1 / 2 + c

lemma hh_smooth (c : ℝ) : ContDiff ℝ ⊤ (hh c) := by unfold hh; fun_prop

lemma leaf {e R : ℝ} (h : R ≤ 4 * e) (c : ℝ) (s : Fin 2 → ℝ) (hs : s ∈ square R) :
    TangentAt (thick e) (graph (hh c)) s := by
  let p : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  let D : (Fin 2 → ℝ) →L[ℝ] ℝ := (1 / 2 : ℝ) • (s 0 • p 1 + s 1 • p 0)
  have hD : HasFDerivAt (hh c) D s := by
    have := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) s).mul (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) s))
    have h2 := (this.const_mul (1 / 2 : ℝ)).add_const c
    refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_))
    change x 0 * x 1 / 2 + c = 1 / 2 * (x 0 * x 1) + c
    ring
  have hG : HasFDerivAt (graph (hh c)) (ContinuousLinearMap.pi ![p 0, p 1, D]) s := by
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · exact hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) s
    · exact hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) s
    · exact hD
  have hval : ∀ w, ContinuousLinearMap.pi ![p 0, p 1, D] w = ![w 0, w 1, 1 / 2 * (s 0 * w 1 + s 1 * w 0)] := by
    intro w; funext i; fin_cases i <;> rfl
  have h0 := abs_lt.1 hs.1
  have h1 := abs_lt.1 hs.2
  refine ⟨hG.differentiableAt, ?_, ![![1, 0, s 1 / 2], ![0, 1, s 0 + -(s 0 / 2)]],
    ⟨s 1 / 2, -(s 0 / 2), abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
  · rw [hG.fderiv]
    intro a b hab
    rw [hval, hval] at hab
    funext i
    fin_cases i
    · exact congrFun hab 0
    · exact congrFun hab 1
  · rw [hG.fderiv]
    have h2 : Set.range (![![1, 0, s 1 / 2], ![0, 1, s 0 + -(s 0 / 2)]] : Fin 2 → Fin 3 → ℝ) =
        {![1, 0, s 1 / 2], ![0, 1, s 0 + -(s 0 / 2)]} := by
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
      rfl
    rw [h2]
    ext x
    rw [Submodule.mem_span_pair]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨w 0, w 1, ?_⟩
      change _ = ContinuousLinearMap.pi ![p 0, p 1, D] w
      rw [hval]
      funext i
      fin_cases i <;> simp
      ring
    · rintro ⟨a, b, rfl⟩
      refine ⟨![a, b], ?_⟩
      change ContinuousLinearMap.pi ![p 0, p 1, D] ![a, b] = _
      rw [hval]
      funext i
      fin_cases i <;> simp
      ring

end W37524

open W37524 in
theorem OMA.solution : type_of% @OMA.S_mo_37524.main := by
  refine ⟨openCase, fun e _ => ⟨fun p => ⟨compact e p, convex e p⟩, fun R hR => ⟨⟨?_, ?_⟩, ?_⟩⟩⟩
  · rintro ⟨h, H⟩
    exact obstruct hR h H
  · intro h
    exact ⟨hh 0, leaf h 0⟩
  · intro h
    refine ⟨hh, hh_smooth, fun p => ⟨p 2 - p 0 * p 1 / 2, ?_, ?_⟩, leaf h⟩
    · funext i
      fin_cases i <;> simp [graph, hh]
    · intro c hc
      have := congrFun hc 2
      simp [graph, hh] at this
      linarith
