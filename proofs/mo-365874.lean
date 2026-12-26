import OMAStatements.S_mo_365874
import Mathlib

open OMA.S_mo_365874

theorem OMA.solution : type_of% @OMA.S_mo_365874.main := by
  refine ⟨?_, ?_⟩
  · -- (1) Positivity, evenness, and 1D heat equation d_t K = d_x^2 K
    intro t x ht
    have h4pt : 0 < 4 * Real.pi * t := by positivity
    have hpos : 0 < heatK1 t x := by
      unfold heatK1
      exact mul_pos (Real.rpow_pos_of_pos h4pt _) (Real.exp_pos _)
    have heven : heatK1 t (-x) = heatK1 t x := by unfold heatK1; simp
    refine ⟨hpos, heven, ?_⟩
    -- Spatial derivatives
    have hdx1 : ∀ s : ℝ, HasDerivAt (heatK1 t) (-(s / (2 * t)) * heatK1 t s) s := fun s => by
      unfold heatK1
      have harg : HasDerivAt (fun u : ℝ => -(u ^ 2) / (4 * t)) (-(2 * s) / (4 * t)) s :=
        ((hasDerivAt_pow 2 s).neg.div_const (4 * t)).congr_deriv (by ring)
      have h := (harg.exp).const_mul ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)))
      refine h.congr_deriv ?_
      field_simp [ht.ne']; ring
    have hdx1_eq : deriv (heatK1 t) = fun s => -(s / (2 * t)) * heatK1 t s :=
      funext fun s => (hdx1 s).deriv
    have hdx2 : HasDerivAt (deriv (heatK1 t)) ((x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatK1 t x) x := by
      rw [hdx1_eq]
      have hlin : HasDerivAt (fun s : ℝ => -(s / (2 * t))) (-(1 / (2 * t))) x :=
        ((hasDerivAt_id' x).div_const (2 * t)).neg.congr_deriv (by ring)
      have h := hlin.mul (hdx1 x)
      refine h.congr_deriv ?_
      field_simp [ht.ne']; ring
    -- Time derivative
    have hdt : HasDerivAt (fun s => heatK1 s x) ((x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatK1 t x) t := by
      unfold heatK1
      have hlin : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) t :=
        ((hasDerivAt_id' t).const_mul (4 * Real.pi)).congr_deriv (mul_one _)
      have hpow : HasDerivAt (fun s : ℝ => (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)))
          (-(1 / (2 * t)) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))) t := by
        have h := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h4pt.ne')).comp t hlin
        refine h.congr_deriv ?_
        rw [Real.rpow_sub h4pt, Real.rpow_one]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi, ht.ne']
      have harg : HasDerivAt (fun s : ℝ => -(x ^ 2) / (4 * s)) (x ^ 2 / (4 * t ^ 2)) t := by
        have hden : HasDerivAt (fun s : ℝ => 4 * s) 4 t :=
          ((hasDerivAt_id' t).const_mul 4).congr_deriv (mul_one 4)
        have h := (hasDerivAt_const t (-(x ^ 2))).fun_div hden (by linarith)
        refine h.congr_deriv ?_
        field_simp [ht.ne']; ring
      have h := hpow.mul harg.exp
      refine h.congr_deriv ?_
      ring
    rw [hdt.deriv, hdx2.deriv]
  · -- (2) Dirichlet half-line heat kernel properties
    intro t x y ht
    have h4pt : 0 < 4 * Real.pi * t := by positivity
    have hfac : dirichletHK t x y = heatK1 t (x - y) * (1 - Real.exp (-(x * y) / t)) := by
      unfold dirichletHK heatK1
      have hexp : Real.exp (-((x + y) ^ 2) / (4 * t)) =
          Real.exp (-((x - y) ^ 2) / (4 * t)) * Real.exp (-(x * y) / t) := by
        rw [← Real.exp_add]
        congr 1; field_simp [ht.ne']; ring
      rw [hexp]; ring
    refine ⟨?_, ?_, ?_, by ring, hfac, fun hx hy => ?_⟩
    · unfold dirichletHK heatK1; simp
    · unfold dirichletHK heatK1; simp
    · unfold dirichletHK heatK1
      have hsq : (y - x) ^ 2 = (x - y) ^ 2 := by ring
      rw [hsq, add_comm y x]
    · rw [hfac]
      have h1 : 0 < heatK1 t (x - y) := by
        unfold heatK1
        exact mul_pos (Real.rpow_pos_of_pos h4pt _) (Real.exp_pos _)
      have h2 : 0 < 1 - Real.exp (-(x * y) / t) := by
        have hneg : -(x * y) / t < 0 := div_neg_of_neg_of_pos (by nlinarith) ht
        linarith [Real.exp_lt_one_iff.mpr hneg]
      exact mul_pos h1 h2
