import OMAStatements.S_mo_215677

/-!
Variation of the abelian Chern-Simons integral and quadratic versus linear torsion invariants.
-/

namespace OMA.S_mo_215677

open scoped Matrix

lemma cont_d {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) : Continuous (deriv a) :=
  ha.continuous_deriv le_rfl

lemma parts {a b : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (pa : Function.Periodic a 1) (pb : Function.Periodic b 1) :
    ∫ z in (0 : ℝ)..1, (deriv a z * b z + a z * deriv b z) = 0 := by
  have da := ha.differentiable one_ne_zero
  have db := hb.differentiable one_ne_zero
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun z => a z * b z) (f' := fun z => deriv a z * b z + a z * deriv b z)
    (fun z _ => (da z).hasDerivAt.mul (db z).hasDerivAt)
    ((((cont_d ha).mul hb.continuous).add
      (ha.continuous.mul (cont_d hb))).intervalIntegrable _ _)
  rw [h]
  have h1 : a 1 = a 0 := by simpa using pa 0
  have h2 : b 1 = b 0 := by simpa using pb 0
  rw [h1, h2, sub_self]

lemma variation (a b α β : ℝ → ℝ) (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β) (pa : Function.Periodic a 1)
    (pb : Function.Periodic b 1) (pα : Function.Periodic α 1) (pβ : Function.Periodic β 1) :
    cs (a + α) (b + β) =
      cs a b + 2 * (∫ z in (0 : ℝ)..1, (β z * deriv a z - α z * deriv b z)) + cs α β := by
  have da := ha.differentiable one_ne_zero
  have db := hb.differentiable one_ne_zero
  have dα := hα.differentiable one_ne_zero
  have dβ := hβ.differentiable one_ne_zero
  have p1 := parts hα hb pα pb
  have p2 := parts ha hβ pa pβ
  have ca := ha.continuous
  have cb := hb.continuous
  have cα := hα.continuous
  have cβ := hβ.continuous
  have ca' := cont_d ha
  have cb' := cont_d hb
  have cα' := cont_d hα
  have cβ' := cont_d hβ
  have i1 : IntervalIntegrable (fun z => b z * deriv a z - a z * deriv b z) MeasureTheory.volume
    (0 : ℝ) 1 := ((cb.mul ca').sub (ca.mul cb')).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun z => 2 * (β z * deriv a z - α z * deriv b z))
    MeasureTheory.volume (0 : ℝ) 1 :=
    (continuous_const.mul ((cβ.mul ca').sub (cα.mul cb'))).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun z => β z * deriv α z - α z * deriv β z) MeasureTheory.volume
    (0 : ℝ) 1 := ((cβ.mul cα').sub (cα.mul cβ')).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun z => deriv α z * b z + α z * deriv b z) MeasureTheory.volume
    (0 : ℝ) 1 := ((cα'.mul cb).add (cα.mul cb')).intervalIntegrable _ _
  have i5 : IntervalIntegrable (fun z => deriv a z * β z + a z * deriv β z) MeasureTheory.volume
    (0 : ℝ) 1 := ((ca'.mul cβ).add (ca.mul cβ')).intervalIntegrable _ _
  have e : ∀ z, (b + β) z * deriv (a + α) z - (a + α) z * deriv (b + β) z =
      ((((b z * deriv a z - a z * deriv b z) + 2 * (β z * deriv a z - α z * deriv b z)) +
        (β z * deriv α z - α z * deriv β z)) + (deriv α z * b z + α z * deriv b z)) -
        (deriv a z * β z + a z * deriv β z) := by
    intro z
    rw [deriv_add (da z) (dα z), deriv_add (db z) (dβ z)]
    simp only [Pi.add_apply]
    ring
  unfold cs
  simp only [e]
  rw [intervalIntegral.integral_sub (((i1.add i2).add i3).add i4) i5,
    intervalIntegral.integral_add ((i1.add i2).add i3) i4,
    intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, p1, p2]
  ring

lemma realize (c : ℝ) : ∃ a b : ℝ → ℝ, (∀ m : ℕ, ContDiff ℝ m a ∧ ContDiff ℝ m b) ∧
      Function.Periodic a 1 ∧ Function.Periodic b 1 ∧ cs a b = c := by
  have hpi := Real.pi_ne_zero
  have hl : ∀ z : ℝ, HasDerivAt (fun z : ℝ => 2 * Real.pi * z) (2 * Real.pi) z := fun z => by
    simpa using (hasDerivAt_id z).const_mul (2 * Real.pi)
  refine ⟨fun z => Real.cos (2 * Real.pi * z),
    fun z => -(c / (2 * Real.pi)) * Real.sin (2 * Real.pi * z), fun m => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  · intro z
    simp only [mul_add, mul_one, Real.cos_add_two_pi]
  · intro z
    simp only [mul_add, mul_one, Real.sin_add_two_pi]
  · have d1 : ∀ z, deriv (fun z : ℝ => Real.cos (2 * Real.pi * z)) z =
        -Real.sin (2 * Real.pi * z) * (2 * Real.pi) := fun z => (hl z).cos.deriv
    have d2 : ∀ z, deriv (fun z : ℝ => -(c / (2 * Real.pi)) * Real.sin (2 * Real.pi * z)) z =
        -(c / (2 * Real.pi)) * (Real.cos (2 * Real.pi * z) * (2 * Real.pi)) :=
      fun z => ((hl z).sin.const_mul _).deriv
    have e : ∀ z : ℝ, -(c / (2 * Real.pi)) * Real.sin (2 * Real.pi * z) *
        (-Real.sin (2 * Real.pi * z) * (2 * Real.pi)) - Real.cos (2 * Real.pi * z) *
        (-(c / (2 * Real.pi)) * (Real.cos (2 * Real.pi * z) * (2 * Real.pi))) = c := by
      intro z
      have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * z)
      have h2 : c / (2 * Real.pi) * (2 * Real.pi) = c := by field_simp
      calc _ = (c / (2 * Real.pi) * (2 * Real.pi)) *
            (Real.sin (2 * Real.pi * z) ^ 2 + Real.cos (2 * Real.pi * z) ^ 2) := by ring
        _ = c := by rw [h1, h2, mul_one]
    unfold cs
    simp only [d1, d2, e]
    simp

end OMA.S_mo_215677

open OMA.S_mo_215677 in
theorem OMA.solution : type_of% @OMA.S_mo_215677.main := by
  refine ⟨variation, realize, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    simp [csInv, dInv, crossProduct, dotProduct, Fin.sum_univ_three]
    ring
  · intro H _ b
    have h1 : ∀ k, b (-k) (-k) = b k k := by intro k; simp
    refine ⟨h1, ?_, ?_⟩
    · rintro ⟨k, hk⟩ hinj
      have h2 : -k = k := hinj (h1 k)
      apply hk
      nth_rewrite 1 [← h2]
      exact neg_add_cancel k
    · intro hnd k l hkl
      rw [← sub_eq_zero]
      apply hnd
      intro m
      have := congrFun hkl m
      simp only at this
      rw [map_sub, AddMonoidHom.sub_apply, this, sub_self]
  · intro p _ k l
    unfold lens
    rw [ZMod.toAddCircle_inj, ← sq, ← sq]
    exact sq_eq_sq_iff_eq_or_eq_neg
  · refine ⟨?_, by decide, by decide⟩
    unfold lens
    rw [ZMod.toAddCircle_inj]
    decide
  · intro N _ k l hkl
    have := congrFun hkl 1
    simpa [lens] using this
