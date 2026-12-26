import OMAStatements.S_mo_452214

/-!
Source: https://mathoverflow.net/questions/452214
Credit: @Cameron-Lyons (Codex)

Lift the displacement of a hypothetical free involution to a complex
logarithm on the slit disk. The imaginary part of the log difference
changes sign on each orbit and must vanish somewhere. Its exponential
there would be positive real, yet the displacement quotient is -1.
-/

namespace OMA.S_mo_452214
noncomputable section
open Set Metric Topology Complex
open scoped ComplexConjugate

/-- Every continuous involution of a nonempty star-convex plane set has a fixed point.
The displacement is lifted to a logarithm along the contraction, starting with a constant
logarithm; the imaginary part of the log difference then changes sign on an orbit. -/
lemma fixedOnStar {S : Set ℂ} {a : ℂ} (h : StarConvex ℝ a S) (ha : a ∈ S)
    (f : S → S) (hf : Continuous f) (hi : ∀ z, f (f z) = z) : ∃ z, f z = z := by
  by_contra! hfree
  have hd z : (f z : ℂ) - z ≠ 0 := sub_ne_zero.2 fun e => hfree z (Subtype.ext e)
  let P : C(unitInterval × S, S) :=
    ⟨fun y => ⟨a + y.1.1 • (y.2.1 - a), h.add_smul_sub_mem y.2.2 y.1.2.1 y.1.2.2⟩, by fun_prop⟩
  let H : C(unitInterval × S, {z : ℂ // z ≠ 0}) := ⟨fun y => ⟨_, hd (P y)⟩, by fun_prop⟩
  have H0 z : H (0, z) = ⟨exp (log (f ⟨a, ha⟩ - a)), exp_ne_zero _⟩ :=
    Subtype.ext (by simp [H, P, exp_log (hd ⟨a, ha⟩)])
  let L := isCoveringMap_exp.liftHomotopy H (.const _ _) H0
  have he z : exp (L (1, z)) = f z - z :=
    (Subtype.ext_iff.1 (congrFun (isCoveringMap_exp.liftHomotopy_lifts H _ H0) (1, z))).trans
      (by simp [H, P])
  have hu : Continuous fun z => (L (1, f z)).im := by fun_prop
  have hv : Continuous fun z => (L (1, z)).im := by fun_prop
  have := h.contractibleSpace ⟨a, ha⟩
  obtain ⟨z, hz⟩ : ∃ z, (L (1, f z)).im = (L (1, z)).im := by
    rcases le_total (L (1, f ⟨a, ha⟩)).im (L (1, ⟨a, ha⟩)).im with h | h
    exacts [intermediate_value_univ₂ (b := f ⟨a, ha⟩) hu hv h (by rwa [hi]),
      intermediate_value_univ₂ (a := f ⟨a, ha⟩) hu hv (by rwa [hi]) h]
  have hn := congrArg re (show exp (L (1, f z) - L (1, z)) = -1 by
    rw [exp_sub, he, he, hi, ← neg_sub, neg_div_self (hd z)])
  rw [exp_re, sub_im, hz, sub_self, Real.cos_zero, mul_one, neg_re, one_re] at hn
  linarith [Real.exp_pos (L (1, f z) - L (1, z)).re]

lemma slit_iff (z : ℂ) : z ∈ slitPlane ↔ ¬opposite z :=
  mem_slitPlane_iff_not_le_zero.trans (not_congr (nonpos_iff.trans and_comm))

/-- An involution acts freely on the complement of its entire fixed set; here that
complement is a convex set C (the disk) cut along the slit. -/
lemma noAction {S C : Set ℂ} (hC : Convex ℝ C) (h1 : C ∩ slitPlane ⊆ S) (h2 : S ⊆ C)
    (ha : ((2⁻¹ : ℝ) : ℂ) ∈ C) : ¬realizes S := by
  rintro ⟨f, hf, hm, hi⟩
  have hT : MapsTo f (C ∩ slitPlane) (C ∩ slitPlane) := fun z hz =>
    ⟨h2 (hm (h1 hz)), (slit_iff _).2 fun h => (slit_iff z).1 hz.2
      ((hi z (h1 hz)).2.1 (((hi _ (hm (h1 hz))).2.2 h).symm.trans (hi z (h1 hz)).1))⟩
  obtain ⟨z, hz⟩ := fixedOnStar ((hC.starConvex ha).inter (starConvex_ofReal_slitPlane
    (by norm_num))) ⟨ha, ofReal_mem_slitPlane.2 (by norm_num)⟩
    (hT.restrict _ _ _) ((hf.mono h1).mapsToRestrict hT) fun z => Subtype.ext (hi _ (h1 z.2)).1
  exact (slit_iff _).1 z.2.2 ((hi _ (h1 z.2)).2.1 (congrArg Subtype.val hz))

lemma noActions : ¬realizes openDisk ∧ ¬realizes fullDisk :=
  ⟨noAction (convex_ball 0 1) (fun z h => ⟨h.1, slitPlane_ne_zero h.2⟩) sdiff_subset (by norm_num),
    noAction (convex_closedBall 0 1) inter_subset_left subset_rfl (by norm_num)⟩

lemma denom {t : ℝ} {z : ℂ} (ht : |t| < 1) (hz : ‖z‖ = 1) : 1 - (t:ℂ)*z ≠ 0 :=
  sub_ne_zero.2 fun h => ht.ne (by simpa [hz] using congrArg norm h.symm)

lemma norm_change {t : ℝ} {z : ℂ} (ht : |t| < 1) (hz : ‖z‖ = 1) : ‖change t z‖ = 1 := by
  have he : 1 - (t:ℂ)*z = z * conj (z - t) := by
    rw [map_sub, conj_ofReal, mul_sub, mul_conj', hz, mul_comm]; simp
  rw [change, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (denom ht hz)), he, norm_mul, hz,
    one_mul, RCLike.norm_conj]

lemma undo_change {t : ℝ} {z : ℂ} (ht : |t| < 1) (hz : ‖z‖ = 1) :
    change (-t) (change t z) = z := by
  have h : change t z * (1 - t*z) = z - t := div_mul_cancel₀ _ (denom ht hz)
  rw [change, div_eq_iff (denom (t := -t) (by rwa [abs_neg]) (norm_change ht hz)), ofReal_neg]
  linear_combination h

lemma radius_abs (t : ↥Radius) : |t.val| < 1 := (abs_of_pos t.2.1).trans_lt t.2.2

lemma coord_norm (x : Annuli) : ‖coord x‖ = x.1.val := by
  rw [coord, norm_mul, norm_change (radius_abs _) x.2.2, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_pos x.1.2.1]

lemma radial (w : ↥openDisk) : ‖w.val‖ ∈ Radius := ⟨norm_pos_iff.2 w.2.2, mem_ball_zero_iff.1 w.2.1⟩

lemma unit_arg (w : ↥openDisk) : ‖w.val / (‖w.val‖:ℂ)‖ = 1 := by
  rw [norm_div, norm_real, norm_norm, div_self (radial w).1.ne']

lemma neg_radial (w : ↥openDisk) : |-‖w.val‖| < 1 := by simpa using (radial w).2

/-- The inverse recovers radius by the norm and reverses the angular transformation. -/
def diskEquiv : Annuli ≃ₜ ↥openDisk where
  toFun x := ⟨coord x, mem_ball_zero_iff.2 ((coord_norm x).trans_lt x.1.2.2),
    norm_pos_iff.1 (x.1.2.1.trans_eq (coord_norm x).symm)⟩
  invFun w := (⟨‖w.1‖, radial w⟩,
    ⟨change (-‖w.1‖) (w / (‖w.1‖:ℂ)), norm_change (neg_radial w) (unit_arg w)⟩)
  left_inv x := by
    refine Prod.ext (Subtype.ext (coord_norm _)) (Subtype.ext ?_)
    change change (-‖coord x‖) (coord x / (‖coord x‖:ℂ)) = x.2
    rw [coord_norm, coord, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 x.1.2.1.ne'),
      undo_change (radius_abs _) x.2.2]
  right_inv w := by
    apply Subtype.ext
    change (‖w.1‖:ℂ) * change ‖w.1‖ (change (-‖w.1‖) (w / (‖w.1‖:ℂ))) = w
    have he := undo_change (neg_radial w) (unit_arg w)
    rw [neg_neg] at he
    rw [he, mul_div_cancel₀ _ (ofReal_ne_zero.2 (radial w).1.ne')]
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold coord change
    exact .mul (by fun_prop) (.div (by fun_prop) (by fun_prop) fun x => denom (radius_abs x.1) x.2.2)
  continuous_invFun := by
    refine .prodMk (by fun_prop) (.subtype_mk ?_ _)
    have h : Continuous fun w : ↥openDisk => w.1 / (‖w.1‖:ℂ) :=
      .div (by fun_prop) (by fun_prop) fun w => ofReal_ne_zero.2 (radial w).1.ne'
    unfold change
    exact .div (by fun_prop) (by fun_prop) fun w => denom (neg_radial w) (unit_arg w)

lemma coord_conj (x : Annuli) :
    coord (x.1, ⟨conj x.2.val, by simp [x.2.2]⟩) = conj (coord x) := by
  simp [coord, change]

lemma fixed_phase (x : Annuli) : conj (coord x) = coord x ↔ x.2.val = 1 ∨ x.2.val = -1 := by
  have hc : conj (coord x) = coord x ↔ conj x.2.val = x.2.val := by
    rw [← coord_conj]
    exact ⟨fun h => congrArg (fun y : Annuli => y.2.1) (diskEquiv.injective
      (a₁ := (x.1, ⟨conj x.2.1, by simp [x.2.2]⟩)) (a₂ := x) (Subtype.ext h)),
      fun h => by simp [coord, h]⟩
  rw [hc]
  exact ⟨fun h => mul_self_eq_one_iff.1 (by simpa [h, x.2.2] using mul_conj' x.2.1),
    by rintro (h | h) <;> simp [h]⟩

lemma negative_phase (x : Annuli) (h : x.2.val = -1) : coord x = -(x.1.val:ℂ) := by
  have he : change x.1.val x.2.val = -1 := by
    rw [change, div_eq_iff (denom (radius_abs x.1) x.2.2), h]; ring
  rw [coord, he, mul_neg_one]

lemma positive_phase (x : Annuli) (h : x.2.val = 1) : coord x = (x.1.val:ℂ) := by
  have he : change x.1.val x.2.val = 1 := by
    rw [change, div_eq_iff (denom (radius_abs x.1) x.2.2), h]; ring
  rw [coord, he, mul_one]

lemma ray_cont : Continuous ray := continuous_ofReal.neg

lemma ray_mem (t : ℝ) (h : 0 ≤ t) : opposite (ray t) ∧ ‖ray t‖ = t := by
  simp [ray, opposite, h, abs_of_nonneg h]

lemma ray_norm {w : ℂ} (hw : opposite w) : ray ‖w‖ = w := by
  rw [ray, ← abs_re_eq_norm.2 hw.1, abs_of_nonpos hw.2]
  apply Complex.ext <;> simp [hw.1]

lemma isOpposite (x : Annuli) : opposite (coord x) ↔ x.2.val = -1 := by
  refine ⟨fun h => ((fixed_phase x).1 (conj_eq_iff_im.2 h.1)).resolve_left fun h1 => ?_,
    fun h => by rw [negative_phase x h]; exact (ray_mem _ x.1.2.1.le).1⟩
  have hn := h.2
  rw [positive_phase x h1, ofReal_re] at hn
  exact not_lt.2 hn x.1.2.1

lemma open_image : oppositeFamily = ray '' Ioo 0 1 := by
  ext z
  refine ⟨fun h => ⟨‖z‖, radial ⟨z, h.1⟩, ray_norm h.2⟩, ?_⟩
  rintro ⟨t, ht, rfl⟩
  have he := ray_mem t ht.1.le
  exact ⟨⟨mem_ball_zero_iff.2 (he.2.trans_lt ht.2), norm_pos_iff.1 (ht.1.trans_eq he.2.symm)⟩, he.1⟩

lemma closed_image : ray '' Icc 0 1 = closedFamily := by
  ext z
  refine ⟨?_, fun h => ⟨‖z‖, ⟨norm_nonneg _, mem_closedBall_zero_iff.1 h.1⟩, ray_norm h.2⟩⟩
  rintro ⟨t, ht, rfl⟩
  exact ⟨mem_closedBall_zero_iff.2 ((ray_mem t ht.1).2.trans_le ht.2), (ray_mem t ht.1).1⟩

def intervalEquiv : unitInterval ≃ₜ ↥closedFamily where
  toFun t := ⟨ray t, closed_image ▸ mem_image_of_mem _ t.2⟩
  invFun w := ⟨‖w.1‖, norm_nonneg _, mem_closedBall_zero_iff.1 w.2.1⟩
  left_inv t := Subtype.ext (ray_mem _ t.2.1).2
  right_inv w := Subtype.ext (ray_norm w.2.2)
  continuous_toFun := (ray_cont.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by fun_prop

lemma close_family : closure oppositeFamily = closedFamily := by
  rw [open_image, ← closed_image]
  refine (closure_minimal (image_mono Ioo_subset_Icc_self)
    (isCompact_Icc.image ray_cont).isClosed).antisymm ?_
  rw [← closure_Ioo zero_ne_one]
  exact image_closure_subset_closure_image ray_cont

lemma close_disk : closure openDisk = fullDisk := by
  rw [fullDisk, ← closure_ball _ one_ne_zero]
  exact (closure_mono sdiff_subset).antisymm (closure_minimal
    ((dense_compl_singleton (0:ℂ)).open_subset_closure_inter isOpen_ball) isClosed_closure)

lemma cayley_denom (s : ℝ) : 1 - I*s ≠ 0 := fun h => by simpa using congrArg re h

lemma cayley_norm (s : ℝ) : ‖cayley s‖ = 1 := by
  have hc : 1 + I*s = conj (1 - I*s) := by simp [sub_eq_add_neg]
  rw [cayley, norm_div, hc, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 (cayley_denom s))]

/-- On the real boundary parameter the angular transformation is a dilation. -/
lemma angle_rule {t : ℝ} (ht : t ∈ Radius) (s : ℝ) :
    change t (cayley s) = cayley ((1+t)/(1-t)*s) := by
  have hu : (1:ℂ) - t ≠ 0 := sub_ne_zero.2 (by exact_mod_cast ht.2.ne')
  have he := cayley_denom ((1+t)/(1-t)*s)
  have hs := cayley_denom s
  rw [change, div_eq_iff (denom (radius_abs ⟨t, ht⟩) (cayley_norm s))]
  unfold cayley
  rw [div_mul_eq_mul_div, eq_div_iff he]
  push_cast
  field_simp
  ring

lemma full_fixed (z : ℂ) (hz : z ∈ fullDisk) :
    conj z = z ↔ ∃ t ∈ Icc (-1:ℝ) 1, (t:ℂ) = z :=
  ⟨fun h => ⟨z.re, abs_le.1 ((abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)),
    conj_eq_iff_re.1 h⟩, by rintro ⟨t, -, rfl⟩; exact conj_ofReal t⟩

end
end OMA.S_mo_452214

theorem OMA.solution : type_of% @OMA.S_mo_452214.main := by
  exact ⟨⟨OMA.S_mo_452214.diskEquiv, fun x => ⟨rfl, OMA.S_mo_452214.coord_norm x,
    OMA.S_mo_452214.coord_conj x, OMA.S_mo_452214.fixed_phase x, OMA.S_mo_452214.isOpposite x,
    OMA.S_mo_452214.negative_phase x⟩⟩, fun _ ht => OMA.S_mo_452214.angle_rule ht,
    OMA.S_mo_452214.close_disk, OMA.S_mo_452214.open_image, OMA.S_mo_452214.close_family,
    ⟨OMA.S_mo_452214.intervalEquiv, fun _ => rfl⟩, OMA.S_mo_452214.full_fixed,
    OMA.S_mo_452214.noActions⟩
