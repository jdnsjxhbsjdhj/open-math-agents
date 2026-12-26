import OMAStatements.S_mo_487298
import Mathlib.Analysis.Calculus.Deriv.Add

open Set Manifold Bundle
open scoped Bundle ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487298.main) := by
  intro h
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ ℝ (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨(riemannianMetricVectorSpace ℝ).inner, (riemannianMetricVectorSpace ℝ).contMDiff.of_le le_top, fun _ _ _ => rfl⟩
  let γ (t : ℝ) := t + max t 0
  have hmono : Monotone γ := fun x y hxy => add_le_add hxy (max_le_max hxy le_rfl)
  have hlen : eVariationOn γ (Icc (-1) 1) = edist (γ (-1)) (γ 1) := by
    rw [edist_comm, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hmono (by norm_num)))]
    simpa only [univ_inter] using (hmono.monotoneOn univ).eVariationOn_eq (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ))
  have hdiff : DifferentiableAt ℝ γ 0 :=
    ((h ℝ ℝ (-1) 1 γ (by norm_num) (continuous_id.add (continuous_id.max continuous_const)).continuousOn
      (hlen.trans_ne (edist_ne_top _ _)) hlen).contDiffOn.differentiableOn (by simp) 0
      (by norm_num [mem_Icc])).differentiableAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hL : deriv γ 0 = 1 := (uniqueDiffOn_Iic 0 0 self_mem_Iic).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_id 0 (Iic 0)).congr_of_mem (fun t ht => by simp [γ, max_eq_right (mem_Iic.1 ht)]) self_mem_Iic)
  have hR : deriv γ 0 = 2 := by
    have h2 := ((hasDerivWithinAt_id (0 : ℝ) (Ici 0)).const_mul 2).congr_of_mem (f₁ := γ) (fun t ht => by simp [γ, max_eq_left (mem_Ici.1 ht)]; ring) self_mem_Ici
    simpa using (uniqueDiffOn_Ici 0 0 self_mem_Ici).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt h2
  norm_num [hL] at hR
