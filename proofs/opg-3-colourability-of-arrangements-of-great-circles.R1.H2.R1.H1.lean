import OMAReductions.R_opg_3_colourability_of_arrangements_of_great_circles_R1_H2_R1
import Mathlib

-- Source: https://www.openproblemgarden.org/op/3_colourability_of_arrangements_of_great_circles
-- Credit: @minimumnz for the imported R1 geometry lemmas.
/-!
# A unique neighbour in the open hemisphere

Take i as equator. On circle j through p, rescale northern vertices to
height one with respect to the i-normal. They now lie on an affine line
parallel to p. A third normal gives an affine coordinate increasing in
the direction p. The last point in this order is exactly the neighbour.
-/

open OMA.S_opg_3_colourability_of_arrangements_of_great_circles (IsArc IsVertex OnCircle)
open OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R1

namespace NorthArc

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {u v w p q r : E}

-- The coordinate axes give actual vertices after normalization.
private lemma pole (h : LinearIndependent ℝ ![u, v, w]) :
    ∃ x : E, OnCircle v x ∧ OnCircle w x ∧ 0 < inner ℝ u x := by
  let T : E →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x a => inner ℝ (![u, v, w] a) x
      map_add' := by intro x y; ext a; exact inner_add_right _ _ _
      map_smul' := by intro c x; ext a; exact inner_smul_right _ _ _ }
  have inj : Function.Injective T := by
    intro x y he
    apply sub_eq_zero.mp
    have hx : T (x - y) = 0 := by rw [map_sub, he, sub_self]
    exact eq_zero_of_inner_three_zero h (congrFun hx 0) (congrFun hx 1) (congrFun hx 2)
  have onto : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T) (by simp [E])).mp inj
  obtain ⟨x, hx⟩ := onto ![1, 0, 0]
  have hu : inner ℝ u x = 1 := congrFun hx 0
  have hv : inner ℝ v x = 0 := congrFun hx 1
  have hw : inner ℝ w x = 0 := congrFun hx 2
  have hx0 : x ≠ 0 := by rintro rfl; simp at hu
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hn : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hpos).le, inv_mul_cancel₀ hpos.ne']
  refine ⟨‖x‖⁻¹ • x, ⟨hn, ?_⟩, ⟨hn, ?_⟩, ?_⟩
  · rw [inner_smul_right, hv, mul_zero]
  · rw [inner_smul_right, hw, mul_zero]
  · rw [inner_smul_right, hu, mul_one]
    exact inv_pos.mpr hpos

private noncomputable def posn (u w p q : E) : ℝ :=
  inner ℝ w q / inner ℝ w p / inner ℝ u q

-- If r is interior to the arc, its rescaled coordinate is strictly larger.
private lemma nearer (hpu : inner ℝ u p = 0) (hpw : inner ℝ w p ≠ 0)
    (hq : 0 < inner ℝ u q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    posn u w p q < posn u w p (a • p + b • q) := by
  have e : posn u w p (a • p + b • q) = posn u w p q + a / (b * inner ℝ u q) := by
    simp only [posn, inner_add_right, inner_smul_right, hpu, mul_zero, zero_add]
    field_simp
    ring
  rw [e]
  exact lt_add_of_pos_right _ (div_pos ha (mul_pos hb hq))

-- Recover the two coefficients using the i and l coordinates.
private lemma resolve (h : LinearIndependent ℝ ![u, v, w])
    (hpu : inner ℝ u p = 0) (hpv : inner ℝ v p = 0) (hpw : inner ℝ w p ≠ 0)
    (hq : 0 < inner ℝ u q) (hqv : inner ℝ v q = 0)
    (hr : 0 < inner ℝ u r) (hrv : inner ℝ v r = 0) :
    q = ((posn u w p q - posn u w p r) * inner ℝ u q) • p +
      (inner ℝ u q / inner ℝ u r) • r := by
  apply sub_eq_zero.mp
  apply eq_zero_of_inner_three_zero h
  · simp only [inner_sub_right, inner_add_right, inner_smul_right, hpu, mul_zero, zero_add]
    rw [div_mul_cancel₀ _ hr.ne', sub_self]
  · simp only [inner_sub_right, inner_add_right, inner_smul_right, hpv, hqv, hrv,
      mul_zero, add_zero, sub_zero]
  · simp only [posn, inner_sub_right, inner_add_right, inner_smul_right]
    field_simp
    ring

end NorthArc

open NorthArc

theorem OMA.solution : OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R1_H2_R1.H1 := by
  intro k n hk hn i p hp hpi
  have hk3 : 3 ≤ k := by omega
  obtain ⟨j, hij, hpj⟩ : ∃ j, i ≠ j ∧ OnCircle (n j) p := by
    obtain ⟨s, t, hst, hs, ht⟩ := hp
    by_cases e : i = s
    · exact ⟨t, fun eq => hst (e.symm.trans eq), ht⟩
    · exact ⟨s, e, hs⟩
  obtain ⟨l, hil, hjl⟩ := exists_third_index hk3 i j
  have h := hn i j l hij hil hjl
  have hpl : inner ℝ (n l) p ≠ 0 :=
    fun he => no_three_circles hn hij hil hjl hpi hpj ⟨hpi.1, he⟩
  let S := {x | IsVertex n x ∧ OnCircle (n j) x ∧ 0 < inner ℝ (n i) x}
  have fin : S.Finite := (vertices_finite hk3 hn).subset fun _ hx => hx.1
  have ne : S.Nonempty := by
    obtain ⟨x, hxj, hxl, hx⟩ := pole h
    exact ⟨x, ⟨j, l, hjl, hxj, hxl⟩, hxj, hx⟩
  obtain ⟨q, ⟨hqv, hqj, hq⟩, hmax⟩ := Set.exists_max_image S (posn (n i) (n l) p) fin ne
  refine ⟨q, ⟨hqv, hq, ?_⟩, ?_⟩
  · have hpq : p ≠ q := by
      intro e
      apply hq.ne'
      rw [← e, hpi.2]
    have hanti : q ≠ -p := by
      intro e
      apply hq.ne'
      rw [e, inner_neg_right, hpi.2, neg_zero]
    refine ⟨hpq, hanti, j, hpj, hqj, ?_⟩
    rintro r hv hrj ⟨a, b, ha, hb, rfl⟩
    have hr : 0 < inner ℝ (n i) (a • p + b • q) := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, hpi.2, mul_zero, zero_add]
      exact mul_pos hb hq
    exact (hmax _ ⟨hv, hrj, hr⟩).not_gt (nearer hpi.2 hpl hq ha hb)
  · rintro r ⟨hrv, hr, _, _, m, hpm, hrm, empty⟩
    have him : i ≠ m := by rintro rfl; exact hr.ne' hrm.2
    have hjm : j = m := by
      by_contra hne
      exact no_three_circles hn hij him hne hpi hpj hpm
    subst m
    have rep := NorthArc.resolve h hpi.2 hpj.2 hpl hq hqj.2 hr hrm.2
    have hb := div_pos hq hr
    rcases (hmax r ⟨hrv, hrm, hr⟩).eq_or_lt with he | hlt
    · rw [he, sub_self, zero_mul, zero_smul, zero_add] at rep
      have hnorm := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) rep
      change ‖q‖ = ‖(inner ℝ (n i) q / inner ℝ (n i) r) • r‖ at hnorm
      rw [hqj.1, norm_smul, Real.norm_of_nonneg hb.le, hrm.1, mul_one] at hnorm
      rw [← hnorm, one_smul] at rep
      exact rep.symm
    · exact (empty q hqv hqj ⟨_, _, mul_pos (sub_pos.mpr hlt) hq, hb, rep⟩).elim
