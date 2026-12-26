import OMAStatements.S_mo_133134
import Mathlib

open OMA.S_mo_133134

theorem OMA.solution : type_of% @OMA.S_mo_133134.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Conservation along streamlines
    intro q w gradW γ h0 hderiv t
    have hzd : ∀ s : ℝ, deriv (fun r => w (γ r)) s = 0 := fun s => by
      rw [(hderiv s).deriv, h0 (γ s)]
    exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt) hzd t 0
  · -- (2) Skew-symmetry of incompressible transport operator
    intro L q u u' v v' hL hu0L hv0L hd hcu hcu' hcv hcv'
    have hskew : ∀ (a a' b b' : ℝ → ℝ), a 0 = a L → b 0 = b L →
        (∀ x ∈ Set.Icc 0 L, HasDerivAt a (a' x) x ∧ HasDerivAt b (b' x) x) →
        ContinuousOn a (Set.Icc 0 L) → ContinuousOn a' (Set.Icc 0 L) →
        ContinuousOn b (Set.Icc 0 L) → ContinuousOn b' (Set.Icc 0 L) →
        (∫ x in (0 : ℝ)..L, q * a' x * b x) = -(∫ x in (0 : ℝ)..L, a x * (q * b' x)) := by
      intro a a' b b' ha0 hb0 hab hca hca' hcb hcb'
      have hi1 : IntervalIntegrable (fun x => q * a' x * b x) MeasureTheory.volume 0 L :=
        ((continuousOn_const.mul hca').mul hcb).intervalIntegrable_of_Icc hL
      have hi2 : IntervalIntegrable (fun x => a x * (q * b' x)) MeasureTheory.volume 0 L :=
        (hca.mul (continuousOn_const.mul hcb')).intervalIntegrable_of_Icc hL
      have hftc : ∫ x in (0 : ℝ)..L, (q * a' x * b x + a x * (q * b' x)) =
          q * (a L * b L) - q * (a 0 * b 0) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => q * (a s * b s)) ?_ (hi1.add hi2)
        intro x hx
        rw [Set.uIcc_of_le hL] at hx
        have hdp := ((hab x hx).1.mul (hab x hx).2).const_mul q
        have hval : q * (a' x * b x + a x * b' x) = q * a' x * b x + a x * (q * b' x) := by ring
        rwa [hval] at hdp
      rw [intervalIntegral.integral_add hi1 hi2, ha0, hb0, sub_self] at hftc
      linarith
    refine ⟨hskew u u' v v' hu0L hv0L hd hcu hcu' hcv hcv', ?_⟩
    have hself := hskew u u' u u' hu0L hu0L (fun x hx => ⟨(hd x hx).1, (hd x hx).1⟩) hcu hcu' hcu hcu'
    have heq : (∫ x in (0 : ℝ)..L, u x * (q * u' x)) = ∫ x in (0 : ℝ)..L, q * u' x * u x :=
      intervalIntegral.integral_congr fun x _ => by ring
    linarith
  · -- (3) 3D divergence product rule
    intro q gu gv u v divQ
    unfold dotProduct
    simp only [Fin.sum_univ_three]
    ring
  · -- (4) Algebra of first integrals
    intro q g1 g2 w1 w2 c1 c2 df h1 h2
    refine ⟨?_, ?_, ?_⟩
    · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, h1, h2, mul_zero, add_zero]
    · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, h1, h2, mul_zero, add_zero]
    · simp only [dotProduct_smul, smul_eq_mul, h1, mul_zero]
  · -- (5) Shear flow divergence-free & nontrivial 2pi-periodic first integral
    intro u
    refine ⟨?_, ?_, ?_, Real.sin_add_two_pi⟩
    · intro x y z; simp [deriv_const]
    · intro x y z; simp [dotProduct, Fin.sum_univ_three]
    · rw [Real.sin_pi_div_two, Real.sin_zero]; norm_num
