-- Credit: @GusEllerm
import OMAReductions.R_mo_257665_R2

namespace OMA.R_mo_257665_R2

open OMA.S_mo_257665 (Sphere)
open scoped Topology unitInterval

private def yCoord (u : I^(Fin 3)) (i : Fin 3) : ℝ :=
  2 * (u i : ℝ) - 1

private def tMax (u : I^(Fin 3)) : ℝ :=
  max |yCoord u 0| (max |yCoord u 1| |yCoord u 2|)

private def aVal (u : I^(Fin 3)) : ℝ :=
  1 - tMax u

private def sSq (u : I^(Fin 3)) : ℝ :=
  (yCoord u 0) ^ 2 + (yCoord u 1) ^ 2 + (yCoord u 2) ^ 2

private lemma abs_yCoord_le_one (u : I^(Fin 3)) (i : Fin 3) : |yCoord u i| ≤ 1 := by
  rw [yCoord, abs_le]; constructor <;> linarith [(u i).2.1, (u i).2.2]

private lemma aVal_eq_zero_iff (u : I^(Fin 3)) :
    aVal u = 0 ↔ u ∈ Cube.boundary (Fin 3) := by
  have h (i) : u i = 0 ∨ u i = 1 ↔ 1 ≤ |yCoord u i| := by
    rw [yCoord, le_abs, ← Set.Icc.coe_eq_zero, ← Set.Icc.coe_eq_one]
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;>
      linarith [(u i).2.1, (u i).2.2]
  rw [aVal, sub_eq_zero, le_antisymm_iff]
  simp [tMax, abs_yCoord_le_one, Cube.boundary, h, Fin.exists_fin_succ]

private lemma denom_pos (u : I^(Fin 3)) : 0 < (aVal u) ^ 2 + sSq u := by
  unfold sSq
  by_contra h
  have h0 : yCoord u 0 = 0 := by nlinarith
  have h1 : yCoord u 1 = 0 := by nlinarith
  have h2 : yCoord u 2 = 0 := by nlinarith
  simp [aVal, tMax, h0, h1, h2] at h

private noncomputable def rVec (u : I^(Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    2 * aVal u * yCoord u 0 / ((aVal u) ^ 2 + sSq u),
    2 * aVal u * yCoord u 1 / ((aVal u) ^ 2 + sSq u),
    2 * aVal u * yCoord u 2 / ((aVal u) ^ 2 + sSq u),
    ((aVal u) ^ 2 - sSq u) / ((aVal u) ^ 2 + sSq u)
  ]

private lemma norm_rVec (u : I^(Fin 3)) : ‖rVec u‖ = 1 := by
  have hd := (denom_pos u).ne'
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  change |2 * aVal u * yCoord u 0 / _| ^ 2 + |2 * aVal u * yCoord u 1 / _| ^ 2 +
    |2 * aVal u * yCoord u 2 / _| ^ 2 + |(aVal u ^ 2 - sSq u) / _| ^ 2 = 1
  simp only [sq_abs]
  unfold sSq at hd ⊢
  field_simp
  ring

private lemma continuous_rVec : Continuous rVec := by
  have hc_y (i : Fin 3) : Continuous fun u : I^(Fin 3) => yCoord u i :=
    (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const
  have hc_a : Continuous aVal :=
    continuous_const.sub ((hc_y 0).abs.max ((hc_y 1).abs.max (hc_y 2).abs))
  have hc_s : Continuous sSq :=
    (((hc_y 0).pow 2).add ((hc_y 1).pow 2)).add ((hc_y 2).pow 2)
  have hc_d := (hc_a.pow 2).add hc_s
  have hne (u : I^(Fin 3)) := (denom_pos u).ne'
  apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
  refine continuous_pi fun i => ?_
  fin_cases i <;> first
    | exact ((continuous_const.mul hc_a).mul (hc_y _)).div hc_d hne
    | exact ((hc_a.pow 2).sub hc_s).div hc_d hne

private noncomputable def southPole : Sphere 3 :=
  ⟨WithLp.toLp 2 ![0, 0, 0, -1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    change Real.sqrt (|(0 : ℝ)| ^ 2 + |(0 : ℝ)| ^ 2 + |(0 : ℝ)| ^ 2 + |(-1 : ℝ)| ^ 2) = 1
    norm_num⟩

private noncomputable def rMap : C(I^(Fin 3), Sphere 3) :=
  ⟨fun u => ⟨rVec u, mem_sphere_zero_iff_norm.mpr (norm_rVec u)⟩,
    continuous_rVec.subtype_mk _⟩

private lemma rMap_eq_south_iff (u : I^(Fin 3)) :
    rMap u = southPole ↔ u ∈ Cube.boundary (Fin 3) := by
  rw [← aVal_eq_zero_iff]
  refine ⟨fun h => ?_, fun ha => ?_⟩
  · have h3 : ((aVal u) ^ 2 - sSq u) / ((aVal u) ^ 2 + sSq u) = -1 :=
      congrArg (fun p : Sphere 3 => p.val 3) h
    rw [div_eq_iff (denom_pos u).ne'] at h3
    nlinarith
  · have hs : sSq u ≠ 0 := by simpa [ha] using (denom_pos u).ne'
    apply Subtype.ext
    ext i
    fin_cases i
    any_goals (change 2 * aVal u * yCoord u _ / _ = 0; simp [ha])
    change ((aVal u) ^ 2 - sSq u) / ((aVal u) ^ 2 + sSq u) = -1
    rw [ha]; field_simp [hs]; ring

private lemma rMap_fib (u v : I^(Fin 3)) (h : rMap u = rMap v) :
    u = v ∨ (u ∈ Cube.boundary (Fin 3) ∧ v ∈ Cube.boundary (Fin 3)) := by
  simp only [← rMap_eq_south_iff, h, and_self]
  refine or_iff_not_imp_right.2 fun hv => ?_
  have hp (w) (hw : rMap w ≠ southPole) : 0 < aVal w :=
    (by simp [aVal, tMax, abs_yCoord_le_one] : 0 ≤ aVal w).lt_of_ne' fun e =>
      hw ((rMap_eq_south_iff w).2 ((aVal_eq_zero_iff w).1 e))
  have hau := hp u (by rwa [h])
  have hav := hp v hv
  have hc (k : Fin 4) : rVec u k = rVec v k := congrArg (fun p : Sphere 3 => p.val k) h
  have L (w) (hw : aVal w ≠ 0) (i : Fin 3) :
      2 * aVal w * yCoord w i / (aVal w ^ 2 + sSq w) /
        (1 + (aVal w ^ 2 - sSq w) / (aVal w ^ 2 + sSq w)) = yCoord w i / aVal w := by
    have hd := (denom_pos w).ne'
    rw [show 1 + (aVal w ^ 2 - sSq w) / (aVal w ^ 2 + sSq w) =
      2 * aVal w ^ 2 / (aVal w ^ 2 + sSq w) by field_simp; ring]
    field_simp
  have hr (i : Fin 3) : yCoord u i / aVal u = yCoord v i / aVal v := by
    rw [← L u hau.ne', ← L v hav.ne']
    have := hc i.castSucc
    fin_cases i <;> exact congrArg₂ (· / ·) this (congrArg (1 + ·) (hc 3))
  have habs (i) : |yCoord u i| / aVal u = |yCoord v i| / aVal v := by
    rw [← abs_of_pos hau, ← abs_of_pos hav, ← abs_div, ← abs_div, hr]
  have ht : tMax u / aVal u = tMax v / aVal v := by
    simp only [tMax, ← max_div_div_right hau.le, ← max_div_div_right hav.le, habs]
  rw [div_eq_div_iff hau.ne' hav.ne'] at ht
  have ha : aVal u = aVal v := by unfold aVal at ht ⊢; linarith
  funext i
  apply Subtype.ext
  have := hr i
  rw [ha, div_left_inj' hav.ne', yCoord, yCoord] at this
  linarith

private lemma rMap_surj : Function.Surjective rMap := by
  intro q
  have hnorm : (q.val 0) ^ 2 + (q.val 1) ^ 2 + (q.val 2) ^ 2 + (q.val 3) ^ 2 = 1 := by
    have hn := mem_sphere_zero_iff_norm.mp q.property
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  by_cases hq3 : q.val 3 = -1
  · refine ⟨0, ((rMap_eq_south_iff 0).2 ⟨0, Or.inl rfl⟩).trans (Subtype.ext ?_)⟩
    ext i
    fin_cases i <;> [change 0 = q.val 0; change 0 = q.val 1;
      change 0 = q.val 2; change -1 = q.val 3] <;> nlinarith
  · have hp : 0 < 1 + q.val 3 := by contrapose! hq3; nlinarith
    have hp0 := hp.ne'
    let w : Fin 3 → ℝ := fun i => q.val i.castSucc / (1 + q.val 3)
    let M : ℝ := max |w 0| (max |w 1| |w 2|)
    have h1M : 0 < 1 + M := add_pos_of_pos_of_nonneg one_pos (le_trans (abs_nonneg _) (le_max_left _ _))
    have h1M0 := h1M.ne'
    let y : Fin 3 → ℝ := fun i => w i / (1 + M)
    have hy_abs (i : Fin 3) : |y i| ≤ 1 := by
      simp only [y, abs_div, abs_of_pos h1M]
      rw [div_le_one h1M]
      linarith [show |w i| ≤ M by fin_cases i <;> simp [M]]
    let u : I^(Fin 3) := fun i => ⟨(y i + 1) / 2, by
      have hi := abs_le.mp (hy_abs i)
      constructor <;> linarith⟩
    refine ⟨u, ?_⟩
    have hyu (i : Fin 3) : yCoord u i = y i := by
      simp [yCoord, u]; ring
    have htmax : tMax u = M / (1 + M) := by
      simp only [tMax, hyu, y, abs_div, abs_of_pos h1M]
      rw [max_div_div_right h1M.le, max_div_div_right h1M.le]
    have ha : aVal u = 1 / (1 + M) := by
      rw [aVal, htmax]; field_simp; ring
    have hw_sq : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = (1 - q.val 3) / (1 + q.val 3) := by
      simp only [w]
      field_simp
      change (q.val 0) ^ 2 + (q.val 1) ^ 2 + (q.val 2) ^ 2 = (1 + q.val 3) * (1 - q.val 3)
      nlinarith
    have hssq : sSq u = ((1 - q.val 3) / (1 + q.val 3)) / (1 + M) ^ 2 := by
      simp only [sSq, hyu, y]
      rw [← hw_sq]
      field_simp
    have hden : (aVal u) ^ 2 + sSq u = (2 / (1 + q.val 3)) / (1 + M) ^ 2 := by
      rw [ha, hssq]
      field_simp
      ring
    have key (i : Fin 3) :
        2 * aVal u * yCoord u i / ((aVal u) ^ 2 + sSq u) = q.val i.castSucc := by
      rw [hden, ha, hyu]; simp only [y, w]; field_simp
    have k3 : ((aVal u) ^ 2 - sSq u) / ((aVal u) ^ 2 + sSq u) = q.val 3 := by
      rw [hden, ha, hssq]; field_simp; ring
    apply Subtype.ext
    ext i
    fin_cases i
    exacts [key 0, key 1, key 2, k3]

end OMA.R_mo_257665_R2

theorem OMA.solution : OMA.R_mo_257665_R2.H2 :=
  ⟨OMA.R_mo_257665_R2.southPole, OMA.R_mo_257665_R2.rMap,
   OMA.R_mo_257665_R2.rMap_surj, OMA.R_mo_257665_R2.rMap_eq_south_iff,
   OMA.R_mo_257665_R2.rMap_fib⟩
