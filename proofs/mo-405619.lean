import OMAStatements.S_mo_405619

open OMA.S_mo_405619
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_405619.main := by
  intro d a b hab u v hu hv
  let e (i : Fin (d + 1)) : Fin (d + 1) → ℝ := Pi.single i 1
  let w (i : Fin (d + 1)) (x : Fin (d + 1) → ℝ) := fderiv ℝ v x (e i)
  have hw (i : Fin (d + 1)) : ContDiff ℝ 1 (w i) :=
    (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  let F (i : Fin (d + 1)) (x : Fin (d + 1) → ℝ) := u x * w i x
  have hF (i : Fin (d + 1)) : ContDiff ℝ 1 (F i) := hu.mul (hw i)
  have hderiv (i : Fin (d + 1)) (x : Fin (d + 1) → ℝ) :
      fderiv ℝ (F i) x (e i) =
        u x * fderiv ℝ (w i) x (e i) + fderiv ℝ u x (e i) * w i x := by
    have h₁ := (hu.differentiable one_ne_zero x).hasFDerivAt
    have h₂ := ((hw i).differentiable one_ne_zero x).hasFDerivAt
    change fderiv ℝ (u * w i) x (e i) = _
    rw [(h₁.mul h₂).fderiv]
    simp [smul_eq_mul, mul_comm]
  have hcont : Continuous (fun x => ∑ i, fderiv ℝ (F i) x (e i)) := by
    exact continuous_finsetSum _ fun i _ =>
      ((hF i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' a b hab F
    (fun i => fderiv ℝ (F i)) ∅ Set.countable_empty
    (fun i => (hF i).continuous.continuousOn)
    (fun x _ i => ((hF i).differentiable one_ne_zero x).hasFDerivAt)
    hcont.integrableOn_Icc
  change (∫ x in Set.Icc a b,
    u x * ∑ i, fderiv ℝ (w i) x (e i) +
      ∑ i, fderiv ℝ u x (e i) * w i x) = _
  rw [← hdiv]
  congr 1
  funext x
  change _ = ∑ i, fderiv ℝ (F i) x (e i)
  simp only [hderiv, Finset.sum_add_distrib, Finset.mul_sum]
