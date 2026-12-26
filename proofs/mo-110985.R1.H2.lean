import OMAReductions.R_mo_110985_R1

-- Credit: @zebramaster
-- Rotate the first two coordinates on each sphere and fix the third.
-- Testing the pair of rotations on two equatorial unit vectors detects both angles.

open scoped Manifold ContDiff
open OMA.S_mo_110985

noncomputable section
namespace SphereTurns

private abbrev E := EuclideanSpace ℝ (Fin 3)

private def turn (p : ℂ × E) : E :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![p.1.re * p.2 0 - p.1.im * p.2 1, p.1.im * p.2 0 + p.1.re * p.2 1, p.2 2]

private theorem turn_smooth : ContDiff ℝ ∞ turn := by
  unfold turn
  apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  have re : ContDiff ℝ ∞ (fun p : ℂ × E => p.1.re) :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have im : ContDiff ℝ ∞ (fun p : ℂ × E => p.1.im) :=
    Complex.imCLM.contDiff.comp contDiff_fst
  have coord (j : Fin 3) : ContDiff ℝ ∞ (fun p : ℂ × E => p.2 j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd
  fin_cases i
  · exact (re.mul (coord 0)).sub (im.mul (coord 1))
  · exact (im.mul (coord 0)).add (re.mul (coord 1))
  · exact coord 2

private theorem sq (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs, add_assoc]

private theorem onSphere (g : Circle) (x : SphereTwo) :
    turn (g, x) ∈ Metric.sphere (0 : E) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hx : ‖(x : E)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.property
  have hg := Circle.normSq_coe g
  rw [Complex.normSq_apply] at hg
  have hh : ‖turn (g, x)‖ ^ 2 = 1 := by
    rw [sq]
    have h := sq x
    rw [hx] at h
    change ((g : ℂ).re * x.val 0 - (g : ℂ).im * x.val 1) ^ 2 +
      ((g : ℂ).im * x.val 0 + (g : ℂ).re * x.val 1) ^ 2 + x.val 2 ^ 2 = 1
    linear_combination (x.val 0 ^ 2 + x.val 1 ^ 2) * hg - h
  nlinarith [norm_nonneg (turn ((g : ℂ), (x : E)))]

private def spin (g : Circle) (x : SphereTwo) : SphereTwo :=
  ⟨turn (g, x), onSphere g x⟩

private theorem smooth :
    ContMDiff ((𝓡 1).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : Circle × SphereTwo => spin p.1 p.2) := by
  let _ : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun g : Circle => (g : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have hs : ContMDiff (𝓡 2) 𝓘(ℝ, E) ∞ (fun x : SphereTwo => (x : E)) :=
    contMDiff_coe_sphere (E := E) (n := 2)
  have h : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℂ × E) ∞
      (fun p : Circle × SphereTwo => ((p.1 : ℂ), (p.2 : E))) :=
    (hc.comp contMDiff_fst).prodMk_space (hs.comp contMDiff_snd)
  exact (turn_smooth.contMDiff.comp h).codRestrict_sphere (fun p => onSphere p.1 p.2)

private theorem spin_one (x : SphereTwo) : spin 1 x = x := by
  apply Subtype.ext
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  funext i
  fin_cases i <;> simp [spin, turn]

private theorem spin_mul (g h : Circle) (x : SphereTwo) : spin (g*h) x = spin g (spin h x) := by
  apply Subtype.ext
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  funext i
  fin_cases i <;> simp [spin, turn, Complex.mul_re, Complex.mul_im] <;> ring

private def base : SphereTwo :=
  ⟨WithLp.toLp 2 ![1,0,0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_succ]⟩

private theorem detect (g : Circle) (h : spin g base = base) : g = 1 := by
  apply Circle.ext
  apply Complex.ext
  · have e := congrArg (fun x : SphereTwo => x.val 0) h
    simpa [spin, turn, base] using e
  · have e := congrArg (fun x : SphereTwo => x.val 1) h
    simpa [spin, turn, base] using e

end SphereTurns

open SphereTurns

theorem OMA.solution : OMA.R_mo_110985_R1.H2 := by
  refine ⟨fun g x => (spin g.1 x.1, spin g.2 x.2), ?_, ?_, ?_, ?_⟩
  · exact (smooth.comp ((contMDiff_fst.comp contMDiff_fst).prodMk
      (contMDiff_fst.comp contMDiff_snd))).prodMk
      (smooth.comp ((contMDiff_snd.comp contMDiff_fst).prodMk
      (contMDiff_snd.comp contMDiff_snd)))
  · intro x
    simp [spin_one]
  · intro g h x
    simp [spin_mul]
  · intro g h
    have ht := h (base, base)
    exact Prod.ext (detect g.1 (congrArg Prod.fst ht)) (detect g.2 (congrArg Prod.snd ht))

end
