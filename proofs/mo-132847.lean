import OMAStatements.S_mo_132847

section
open OMA.S_mo_132847 Set Topology MeasureTheory

noncomputable def shearK (K : Knot) (b : ℝ) : Knot where
  x t := K.x t + b * K.y t
  y := K.y
  z t := K.z t + b / 2 * K.y t ^ 2
  u t := K.u t + b * K.v t
  v := K.v
  sx := K.sx.add (contDiff_const.mul K.sy)
  sy := K.sy
  sz := K.sz.add (contDiff_const.mul (K.sy.pow 2))
  su := K.su.add (contDiff_const.mul K.sv)
  sv := K.sv
  px t := by simp [K.px t, K.py t]
  py := K.py
  pz t := by simp [K.pz t, K.py t]
  pu t := by simp [K.pu t, K.pv t]
  pv := K.pv
  dx t := (K.dx t).add ((K.dy t).const_mul b)
  dy := K.dy
  contact t := ((K.contact t).add (((K.dy t).pow 2).const_mul _)).congr_deriv (by ring)
  regular t ht hv := K.regular t (by simp_all) hv
  embedded a c hx hy hz := K.embedded a c (by simp_all) hy (by simp_all)

lemma deformK {K M : Knot} (h : Isotopic K M) (b : ℝ) : Isotopic K (shearK M b) :=
  .trans _ _ _ h (.rel _ _ ⟨fun s => shearK M (s * b), by cases M; simp [shearK], by simp, by
    cases M; rintro _ (rfl | rfl | rfl) <;> simp only [shearK] <;> fun_prop⟩)

lemma slopeK (K : Knot) {a d : ℝ} (had : a < d) : ∃ b ∈ Ioo a d, Ordinary (shearK K b) := by
  let f t := -K.u t / K.v t
  obtain ⟨b, hb, hout⟩ := not_subset.1 fun h : Ioo a d ⊆ f '' {t | HasDerivAt f 0 t} =>
    had.not_ge (by simpa using measure_mono_null h (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      volume (f' := 0) (fun t ht => HasFDerivAt.hasFDerivWithinAt (hasFDerivAt_iff_hasDerivAt.2 ht))
      (by simp [ContinuousLinearMap.det])))
  refine ⟨b, hb, fun t (ht : K.u t + b * K.v t = 0) hbad => ?_⟩
  have hv : K.v t ≠ 0 := fun h => K.regular t (by simp_all) h
  have U := (K.su.differentiable (by simp) t).hasDerivAt
  have V := (K.sv.differentiable (by simp) t).hasDerivAt
  exact hout ⟨t, (U.fun_neg.div V hv).congr_deriv (div_eq_zero_iff.2 (.inl (by
    linear_combination -K.v t * (U.add (V.const_mul b)).deriv.symm.trans hbad + deriv K.v t * ht))),
    (div_eq_iff hv).2 (by linarith)⟩

lemma widenK {K : Knot} {s : ℝ} (hs : s ≠ 0) (h : ∀ t, K.u t = 0 → 0 < s * K.v t) : Gap K := by
  let w t := (K.u t, K.v t)
  have := isCompact_iff_compactSpace.1 (Function.Periodic.compact_of_continuous (f := w)
    (fun t => Prod.ext (K.pu t) (K.pv t)) one_ne_zero (K.su.continuous.prodMk K.sv.continuous))
  have hc : IsClosed ({q : range w × ℝ | q.1.1.1 + q.2 * q.1.1.2 = 0} ∩ {q | s * q.1.1.2 ≤ 0}) :=
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)
  obtain ⟨a, d, had, sub⟩ := (isClosedMap_snd_of_compactSpace _ hc).isOpen_compl.exists_Ioo_subset
    ⟨0, by rintro ⟨⟨⟨_, t, rfl⟩, b⟩, ⟨ht, hle⟩, rfl⟩; exact (h t (by simpa [w] using ht)).not_ge hle⟩
  exact ⟨s, a, d, hs, had, fun b hb t ht => not_le.1 fun hn => sub hb ⟨(⟨_, t, rfl⟩, b), ⟨ht, hn⟩, rfl⟩⟩

lemma stableK {g : ℝ → ℝ} (hg : Continuous g) {t : ℝ} (ht : g t ≠ 0) :
    ∀ᶠ r in 𝓝 t, g r ≠ 0 ∧ (0 < g r ↔ 0 < g t) :=
  ((hg.mul continuous_const).continuousAt.eventually (lt_mem_nhds (mul_self_pos.2 ht))).mono
    fun r hr => ⟨left_ne_zero_of_mul hr.ne', pos_iff_pos_of_mul_pos hr⟩

lemma signsK {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : 0 < x * y ↔ (0 < x ↔ 0 < y) := by
  rcases hx.lt_or_gt with h | h <;> rcases hy.lt_or_gt with k | k <;>
    simp [mul_pos_iff, h, k, h.not_gt, k.not_gt]

lemma fromK {K : Knot} (h : Binary K) : Gap K := by
  obtain ⟨p, ⟨-, arc, cusp⟩, -, low⟩ := h
  let f t := if K.u t = 0 then 0 < K.v t else (p t = 1 ↔ 0 < K.u t)
  have lc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 fun t => by
    by_cases ht : K.u t = 0
    · have hv := K.regular t ht
      filter_upwards [stableK K.sv.continuous hv, cusp t ht] with r hr hp
      by_cases hu : K.u r = 0 <;> simp [f, ht, hu, hp, low t ht, hr.2, signsK, hv] <;> tauto
    · filter_upwards [stableK K.su.continuous ht, arc t ht] with r hr hp
      simp [f, ht, hr, hp]
  have e t (ht : K.u t = 0) : f 0 = (0 < K.v t) :=
    (lc.apply_eq_of_preconnectedSpace t 0).symm.trans (if_pos ht)
  by_cases h0 : f 0
  · exact widenK one_ne_zero fun t ht => by simpa [e t ht] using h0
  · exact widenK (s := -1) (by norm_num) fun t ht => by
      simpa [e t ht, (K.regular t ht).le_iff_lt] using h0

lemma makeK (K : Knot) {s : ℝ} (hs : s ≠ 0) (h : ∀ t, K.u t = 0 → 0 < s * K.v t) : Binary K :=
  ⟨fun t => if 0 < K.u t * s then 1 else 0, ⟨fun t => by simp [K.pu t], fun t ht =>
    (stableK K.su.continuous ht).mono fun r hr => by simp [signsK hr.1 hs, signsK ht hs, hr.2],
    fun t ht => .of_forall fun r hr => by
      simp [ht, signsK hr hs, signsK hr (K.regular t ht), (signsK hs (K.regular t ht)).1 (h t ht)]⟩,
    fun t => (ite_eq_or_eq _ _ _).symm, fun t ht => by simp [ht]⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_132847.main := by
  exact fun K => ⟨fun ⟨_, L, i, _, h⟩ => ⟨L, i, fromK h⟩, fun ⟨M, i, s, a, d, hs, h, g⟩ =>
    let ⟨b, hb, o⟩ := slopeK M h
    let ⟨p, hp, q⟩ := makeK (shearK M b) hs (g b hb)
    ⟨⟨_, deformK i b, o, p, hp⟩, _, deformK i b, o, p, hp, q⟩⟩
