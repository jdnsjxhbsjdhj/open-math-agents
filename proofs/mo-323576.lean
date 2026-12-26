import OMAStatements.S_mo_323576

noncomputable section

open Set Filter Topology OMA.S_mo_323576

namespace Mo323576

/-!
Disproof of `mo-323576`:
Using the Clifford torus embedding `phi : D²(2) × T³ ↪ S⁵ ⊂ ℝ^{Fin 3 × Fin 2}`,
we choose `ρ = ![1.2, 1.4, 1.6]`, `c = ![0, 0, 0]`, `cU = π`.
- For each `a : Fin 3`, `V a = {q ∈ S⁵ | q (a, 1) = 0, q (a, 0) > 0, ‖d(q)‖ ≤ ρ a}` is a
  compact connected 4D Seifert volume of `torusW phi (ρ a) a 0` with constant normal
  `n a _ = EuclideanSpace.single (a, 1) 1`.
- `VU = {q ∈ S⁵ | q (2, 1) = 0, q (2, 0) < 0, radSq q 1 = 1/3, radSq q 0 ≤ 1/3}` is a
  compact connected 3D Seifert volume of `torusU phi π` with nowhere-vanishing 3-form `η`.
- Every `q ∈ V 2` has `q (2, 0) > 0`, while every `q ∈ VU` has `q (2, 0) < 0`, so
  `(⋂ a, V a) ∩ VU = ∅`. Thus `InGeneralPosition` holds vacuously and `quarticCount = 0 ≠ ±1`.
-/

/-- Smoothness order `C^∞` in `WithTop ℕ∞`. -/
abbrev smoothOrd : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Coordinate projection `E6 →L[ℝ] ℝ`. -/
def proj6 (ij : Fin 3 × Fin 2) : E6 →L[ℝ] ℝ := EuclideanSpace.proj ij

/-- Coordinate projection `Plane →L[ℝ] ℝ`. -/
def proj2 (k : Fin 2) : Plane →L[ℝ] ℝ := EuclideanSpace.proj k

/-- Squared radius of the `a`-th complex coordinate in `E6`. -/
def radSq (q : E6) (a : Fin 3) : ℝ :=
  (q (a, 0)) ^ 2 + (q (a, 1)) ^ 2

/-- Sum of squares of all coordinates of `q : E6`. -/
def normSq6 (q : E6) : ℝ :=
  ∑ ij : Fin 3 × Fin 2, (q ij) ^ 2

private lemma normSq6_eq_radSq (q : E6) :
    normSq6 q = radSq q 0 + radSq q 1 + radSq q 2 := by
  simp only [normSq6, radSq, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]

private lemma norm_sq_eq_normSq6 (q : E6) : ‖q‖ ^ 2 = normSq6 q := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma mem_S5_iff (q : E6) : q ∈ S5 ↔ normSq6 q = 1 := by
  rw [S5, Metric.mem_sphere, dist_zero_right]
  constructor
  · intro h; rw [← norm_sq_eq_normSq6, h, one_pow]
  · intro h
    have h2 : ‖q‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_eq_normSq6, h, one_pow]
    have hle : 0 ≤ ‖q‖ := norm_nonneg q
    nlinarith

/-- Recover the 2D disc coordinate `d ∈ Plane` from `q : E6`. -/
def dCoord (q : E6) : Plane :=
  WithLp.toLp 2 ![20 * (radSq q 0 - 1 / 3), 20 * (radSq q 1 - 1 / 3)]

private lemma dCoord_apply_zero (q : E6) : dCoord q 0 = 20 * (radSq q 0 - 1 / 3) := rfl
private lemma dCoord_apply_one (q : E6) : dCoord q 1 = 20 * (radSq q 1 - 1 / 3) := rfl

private lemma norm_dCoord_sq (q : E6) :
    ‖dCoord q‖ ^ 2 = (20 * (radSq q 0 - 1 / 3)) ^ 2 + (20 * (radSq q 1 - 1 / 3)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [dCoord_apply_zero, dCoord_apply_one, Real.norm_eq_abs, sq_abs]

/-- Squared radii `r_0^2, r_1^2, r_2^2` as functions of `d : Plane`. -/
def rSq (d : Plane) (a : Fin 3) : ℝ :=
  match a with
  | 0 => 1 / 3 + d 0 / 20
  | 1 => 1 / 3 + d 1 / 20
  | 2 => 1 / 3 - (d 0 + d 1) / 20

private lemma rSq_pos {d : Plane} (hd : ‖d‖ < 2) (a : Fin 3) : 0 < rSq d a := by
  have h0 : |d 0| < 2 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le d 0) hd
  have h1 : |d 1| < 2 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le d 1) hd
  rw [abs_lt] at h0 h1
  fin_cases a <;> dsimp only [rSq] <;> linarith

private lemma rSq_sum (d : Plane) : rSq d 0 + rSq d 1 + rSq d 2 = 1 := by
  dsimp only [rSq]; ring

/-- The Clifford-torus thickened embedding `D²(2) × T³ → S⁵ ⊂ E6`. -/
def phi (p : Plane × (Fin 3 → ℝ)) : E6 :=
  WithLp.toLp 2 fun ij : Fin 3 × Fin 2 =>
    if ij.2 = 0 then Real.sqrt (rSq p.1 ij.1) * Real.cos (p.2 ij.1)
    else Real.sqrt (rSq p.1 ij.1) * Real.sin (p.2 ij.1)

private lemma phi_apply_zero (d : Plane) (θ : Fin 3 → ℝ) (a : Fin 3) :
    phi (d, θ) (a, 0) = Real.sqrt (rSq d a) * Real.cos (θ a) := rfl

private lemma phi_apply_one (d : Plane) (θ : Fin 3 → ℝ) (a : Fin 3) :
    phi (d, θ) (a, 1) = Real.sqrt (rSq d a) * Real.sin (θ a) := rfl

private lemma radSq_phi {d : Plane} (hd : ‖d‖ < 2) (θ : Fin 3 → ℝ) (a : Fin 3) :
    radSq (phi (d, θ)) a = rSq d a := by
  simp only [radSq, phi_apply_zero, phi_apply_one]
  have hpos : 0 ≤ rSq d a := (rSq_pos hd a).le
  calc (Real.sqrt (rSq d a) * Real.cos (θ a)) ^ 2 + (Real.sqrt (rSq d a) * Real.sin (θ a)) ^ 2
      = (Real.sqrt (rSq d a)) ^ 2 * (Real.cos (θ a) ^ 2 + Real.sin (θ a) ^ 2) := by ring
    _ = rSq d a * 1 := by rw [Real.sq_sqrt hpos, Real.cos_sq_add_sin_sq]
    _ = rSq d a := mul_one _

private lemma dCoord_phi {d : Plane} (hd : ‖d‖ < 2) (θ : Fin 3 → ℝ) :
    dCoord (phi (d, θ)) = d := by
  ext i
  fin_cases i
  · change dCoord (phi (d, θ)) 0 = d 0
    simp only [dCoord_apply_zero, radSq_phi hd θ 0, rSq]; ring
  · change dCoord (phi (d, θ)) 1 = d 1
    simp only [dCoord_apply_one, radSq_phi hd θ 1, rSq]; ring

private lemma phi_mem_S5 {d : Plane} (hd : ‖d‖ < 2) (θ : Fin 3 → ℝ) :
    phi (d, θ) ∈ S5 := by
  rw [mem_S5_iff, normSq6_eq_radSq, radSq_phi hd θ 0, radSq_phi hd θ 1, radSq_phi hd θ 2, rSq_sum]

private lemma cos_sin_eq_iff (a b : ℝ) :
    (Real.cos a = Real.cos b ∧ Real.sin a = Real.sin b) ↔ ∃ k : ℤ, a - b = 2 * Real.pi * k := by
  constructor
  · rintro ⟨hc, hs⟩
    have hcos : Real.cos (a - b) = 1 := by
      rw [Real.cos_sub, hc, hs, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    rcases (Real.cos_eq_one_iff (a - b)).mp hcos with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    have hab : a = b + k * (2 * Real.pi) := by linarith
    rw [hab, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩

private lemma phi_contDiffOn :
    ContDiffOn ℝ smoothOrd phi (Metric.ball (0 : Plane) 2 ×ˢ Set.univ) := by
  have heq : phi = (EuclideanSpace.equiv (Fin 3 × Fin 2) ℝ).symm ∘ fun p : Plane × (Fin 3 → ℝ) =>
      fun ij : Fin 3 × Fin 2 =>
        if ij.2 = 0 then Real.sqrt (rSq p.1 ij.1) * Real.cos (p.2 ij.1)
        else Real.sqrt (rSq p.1 ij.1) * Real.sin (p.2 ij.1) := rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 3 × Fin 2) ℝ).symm.contDiff.comp_contDiffOn ?_
  rw [contDiffOn_pi]
  intro ij
  have hrSq_smooth : ContDiffOn ℝ smoothOrd (fun p : Plane × (Fin 3 → ℝ) => rSq p.1 ij.1)
      (Metric.ball (0 : Plane) 2 ×ˢ Set.univ) := by
    have hproj : ∀ k : Fin 2, ContDiff ℝ smoothOrd (fun p : Plane × (Fin 3 → ℝ) => p.1 k) :=
      fun k => (proj2 k).contDiff.comp contDiff_fst
    rcases ij with ⟨a, b⟩
    fin_cases a
    · exact contDiffOn_const.add ((hproj 0).contDiffOn.div_const 20)
    · exact contDiffOn_const.add ((hproj 1).contDiffOn.div_const 20)
    · exact contDiffOn_const.sub (((hproj 0).add (hproj 1)).contDiffOn.div_const 20)
  have hsqrt : ContDiffOn ℝ smoothOrd
      (fun p : Plane × (Fin 3 → ℝ) => Real.sqrt (rSq p.1 ij.1))
      (Metric.ball (0 : Plane) 2 ×ˢ Set.univ) :=
    hrSq_smooth.sqrt fun p hp => (rSq_pos (by simpa [Metric.mem_ball, dist_zero_right] using hp.1) ij.1).ne'
  have hθ : ContDiffOn ℝ smoothOrd (fun p : Plane × (Fin 3 → ℝ) => p.2 ij.1)
      (Metric.ball (0 : Plane) 2 ×ˢ Set.univ) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) ij.1).contDiff.comp contDiff_snd).contDiffOn
  by_cases h2 : ij.2 = 0
  · simp only [h2, ↓reduceIte]
    exact hsqrt.mul (Real.contDiff_cos.comp_contDiffOn hθ)
  · simp only [h2, ↓reduceIte]
    exact hsqrt.mul (Real.contDiff_sin.comp_contDiffOn hθ)

private lemma hasFDerivAt_proj6 (ij : Fin 3 × Fin 2) (q : E6) :
    HasFDerivAt (fun x : E6 => x ij) (proj6 ij) q :=
  (proj6 ij).hasFDerivAt

private lemma hasFDerivAt_radSq (a : Fin 3) (q : E6) :
    HasFDerivAt (fun x : E6 => radSq x a)
      ((2 * q (a, 0)) • proj6 (a, 0) + (2 * q (a, 1)) • proj6 (a, 1)) q := by
  have h0 : HasFDerivAt (fun x : E6 => (x (a, 0)) ^ 2) ((2 * q (a, 0)) • proj6 (a, 0)) q := by
    have h := (hasFDerivAt_proj6 (a, 0) q).mul (hasFDerivAt_proj6 (a, 0) q)
    have heq : (fun x : E6 => (x (a, 0)) ^ 2) = fun x => x (a, 0) * x (a, 0) := funext fun x => sq _
    rw [heq]
    have hderiv : q (a, 0) • proj6 (a, 0) + q (a, 0) • proj6 (a, 0) = (2 * q (a, 0)) • proj6 (a, 0) := by
      rw [← add_smul, two_mul]
    rwa [hderiv] at h
  have h1 : HasFDerivAt (fun x : E6 => (x (a, 1)) ^ 2) ((2 * q (a, 1)) • proj6 (a, 1)) q := by
    have h := (hasFDerivAt_proj6 (a, 1) q).mul (hasFDerivAt_proj6 (a, 1) q)
    have heq : (fun x : E6 => (x (a, 1)) ^ 2) = fun x => x (a, 1) * x (a, 1) := funext fun x => sq _
    rw [heq]
    have hderiv : q (a, 1) • proj6 (a, 1) + q (a, 1) • proj6 (a, 1) = (2 * q (a, 1)) • proj6 (a, 1) := by
      rw [← add_smul, two_mul]
    rwa [hderiv] at h
  exact h0.add h1

private lemma hasFDerivAt_normSq6 (q : E6) :
    HasFDerivAt normSq6
      (∑ ij : Fin 3 × Fin 2, (2 * q ij) • proj6 ij) q := by
  have hterm : ∀ ij : Fin 3 × Fin 2,
      HasFDerivAt (fun x : E6 => (x ij) ^ 2) ((2 * q ij) • proj6 ij) q := fun ij => by
    have h := (hasFDerivAt_proj6 ij q).mul (hasFDerivAt_proj6 ij q)
    have heq : (fun x : E6 => (x ij) ^ 2) = fun x => x ij * x ij := funext fun x => sq _
    rw [heq]
    have hderiv : q ij • proj6 ij + q ij • proj6 ij = (2 * q ij) • proj6 ij := by
      rw [← add_smul, two_mul]
    rwa [hderiv] at h
  exact HasFDerivAt.fun_sum fun ij (_ : ij ∈ Finset.univ) => hterm ij

private lemma fderiv_phi_injective {d : Plane} (hd : ‖d‖ < 2) (θ : Fin 3 → ℝ) :
    Function.Injective (fderiv ℝ phi (d, θ)) := by
  have hopen : IsOpen (Metric.ball (0 : Plane) 2 ×ˢ (Set.univ : Set (Fin 3 → ℝ))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hmem : (d, θ) ∈ Metric.ball (0 : Plane) 2 ×ˢ (Set.univ : Set (Fin 3 → ℝ)) :=
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using hd, trivial⟩
  have hdiff_phi : DifferentiableAt ℝ phi (d, θ) :=
    (phi_contDiffOn.differentiableOn (by simp [smoothOrd])).differentiableAt (hopen.mem_nhds hmem)
  intro v1 v2 hv
  suffices h0 : ∀ v : Plane × (Fin 3 → ℝ), fderiv ℝ phi (d, θ) v = 0 → v = 0 by
    have hsub : fderiv ℝ phi (d, θ) (v1 - v2) = 0 := by rw [map_sub, hv, sub_self]
    exact sub_eq_zero.mp (h0 (v1 - v2) hsub)
  intro v hv0
  have hnhds : Metric.ball (0 : Plane) 2 ×ˢ (Set.univ : Set (Fin 3 → ℝ)) ∈ 𝓝 (d, θ) :=
    hopen.mem_nhds hmem
  -- 1. Recover v.1 0 = 0 and v.1 1 = 0 by composing with dCoord_0 and dCoord_1
  have hv_d0 : v.1 0 = 0 := by
    let F0 : E6 → ℝ := fun q => 20 * (radSq q 0 - 1 / 3)
    have hF0 : DifferentiableAt ℝ F0 (phi (d, θ)) :=
      (((hasFDerivAt_radSq 0 (phi (d, θ))).sub_const (1 / 3)).const_mul 20).differentiableAt
    have hcomp : HasFDerivAt (F0 ∘ phi) (fderiv ℝ F0 (phi (d, θ)) |>.comp (fderiv ℝ phi (d, θ))) (d, θ) :=
      hF0.hasFDerivAt.comp (d, θ) hdiff_phi.hasFDerivAt
    have hconst_eq : F0 ∘ phi =ᶠ[𝓝 (d, θ)] fun p : Plane × (Fin 3 → ℝ) => p.1 0 := by
      filter_upwards [hnhds] with p hp
      have hp' : ‖p.1‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hp.1
      simp only [Function.comp_apply, F0, radSq_phi hp' p.2 0, rSq]; ring
    have hlin : HasFDerivAt (fun p : Plane × (Fin 3 → ℝ) => p.1 0)
        ((proj2 0).comp (ContinuousLinearMap.fst ℝ Plane (Fin 3 → ℝ))) (d, θ) :=
      ((proj2 0).comp (ContinuousLinearMap.fst ℝ Plane (Fin 3 → ℝ))).hasFDerivAt
    have heq := (hcomp.congr_of_eventuallyEq hconst_eq.symm).unique hlin
    have := congrArg (fun L => L v) heq
    simpa [ContinuousLinearMap.comp_apply, proj2, hv0] using this.symm
  have hv_d1 : v.1 1 = 0 := by
    let F1 : E6 → ℝ := fun q => 20 * (radSq q 1 - 1 / 3)
    have hF1 : DifferentiableAt ℝ F1 (phi (d, θ)) :=
      (((hasFDerivAt_radSq 1 (phi (d, θ))).sub_const (1 / 3)).const_mul 20).differentiableAt
    have hcomp : HasFDerivAt (F1 ∘ phi) (fderiv ℝ F1 (phi (d, θ)) |>.comp (fderiv ℝ phi (d, θ))) (d, θ) :=
      hF1.hasFDerivAt.comp (d, θ) hdiff_phi.hasFDerivAt
    have hconst_eq : F1 ∘ phi =ᶠ[𝓝 (d, θ)] fun p : Plane × (Fin 3 → ℝ) => p.1 1 := by
      filter_upwards [hnhds] with p hp
      have hp' : ‖p.1‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hp.1
      simp only [Function.comp_apply, F1, radSq_phi hp' p.2 1, rSq]; ring
    have hlin : HasFDerivAt (fun p : Plane × (Fin 3 → ℝ) => p.1 1)
        ((proj2 1).comp (ContinuousLinearMap.fst ℝ Plane (Fin 3 → ℝ))) (d, θ) :=
      ((proj2 1).comp (ContinuousLinearMap.fst ℝ Plane (Fin 3 → ℝ))).hasFDerivAt
    have heq := (hcomp.congr_of_eventuallyEq hconst_eq.symm).unique hlin
    have := congrArg (fun L => L v) heq
    simpa [ContinuousLinearMap.comp_apply, proj2, hv0] using this.symm
  -- 2. Recover v.2 a = 0 for each a : Fin 3 via Fa(q) = cos(θ a) q(a,1) - sin(θ a) q(a,0)
  have hv_θ : ∀ a : Fin 3, v.2 a = 0 := by
    intro a
    let Fa : E6 → ℝ := fun q => Real.cos (θ a) * q (a, 1) - Real.sin (θ a) * q (a, 0)
    have hFa : DifferentiableAt ℝ Fa (phi (d, θ)) :=
      (((hasFDerivAt_proj6 (a, 1) (phi (d, θ))).const_mul (Real.cos (θ a))).sub
        ((hasFDerivAt_proj6 (a, 0) (phi (d, θ))).const_mul (Real.sin (θ a)))).differentiableAt
    have hcomp : HasFDerivAt (Fa ∘ phi) (fderiv ℝ Fa (phi (d, θ)) |>.comp (fderiv ℝ phi (d, θ))) (d, θ) :=
      hFa.hasFDerivAt.comp (d, θ) hdiff_phi.hasFDerivAt
    have hsin_eq : Fa ∘ phi = fun p : Plane × (Fin 3 → ℝ) =>
        Real.sqrt (rSq p.1 a) * Real.sin (p.2 a - θ a) := by
      funext ⟨d', θ'⟩
      simp only [Function.comp_apply, Fa, phi_apply_zero, phi_apply_one, Real.sin_sub]
      ring
    have hsqrt_diff : DifferentiableAt ℝ (fun p : Plane × (Fin 3 → ℝ) => Real.sqrt (rSq p.1 a)) (d, θ) := by
      have hr : ContDiffAt ℝ smoothOrd (fun p : Plane × (Fin 3 → ℝ) => rSq p.1 a) (d, θ) := by
        have hproj : ∀ k : Fin 2, ContDiff ℝ smoothOrd (fun p : Plane × (Fin 3 → ℝ) => p.1 k) :=
          fun k => (proj2 k).contDiff.comp contDiff_fst
        fin_cases a
        · exact (contDiff_const.add ((hproj 0).div_const 20)).contDiffAt
        · exact (contDiff_const.add ((hproj 1).div_const 20)).contDiffAt
        · exact (contDiff_const.sub (((hproj 0).add (hproj 1)).div_const 20)).contDiffAt
      exact (hr.sqrt (rSq_pos hd a).ne').differentiableAt (by simp [smoothOrd])
    let Lθa : Plane × (Fin 3 → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).comp
        (ContinuousLinearMap.snd ℝ Plane (Fin 3 → ℝ))
    have hθa : HasFDerivAt (fun p : Plane × (Fin 3 → ℝ) => p.2 a - θ a) Lθa (d, θ) :=
      Lθa.hasFDerivAt.sub_const (θ a)
    have hsin_deriv : HasFDerivAt (fun p : Plane × (Fin 3 → ℝ) => Real.sin (p.2 a - θ a)) Lθa (d, θ) := by
      have h := (Real.hasDerivAt_sin (θ a - θ a)).comp_hasFDerivAt (d, θ) hθa
      have h1 : (Real.cos (θ a - θ a)) • Lθa = Lθa := by simp [sub_self, Real.cos_zero]
      rwa [h1] at h
    have hprod : HasFDerivAt (fun p : Plane × (Fin 3 → ℝ) =>
        Real.sqrt (rSq p.1 a) * Real.sin (p.2 a - θ a))
        (Real.sqrt (rSq d a) • Lθa) (d, θ) := by
      have h := hsqrt_diff.hasFDerivAt.mul hsin_deriv
      have h1 : Real.sqrt (rSq d a) • Lθa + Real.sin (θ a - θ a) •
          fderiv ℝ (fun p : Plane × (Fin 3 → ℝ) => Real.sqrt (rSq p.1 a)) (d, θ) =
          Real.sqrt (rSq d a) • Lθa := by simp [sub_self, Real.sin_zero]
      rwa [h1] at h
    rw [hsin_eq] at hcomp
    have heq := hcomp.unique hprod
    have hval : (0 : ℝ) = Real.sqrt (rSq d a) * v.2 a := by
      have h0 := congrArg (fun L => L v) heq
      change fderiv ℝ Fa (phi (d, θ)) (fderiv ℝ phi (d, θ) v) = Real.sqrt (rSq d a) * v.2 a at h0
      simpa [hv0] using h0
    have hrt : Real.sqrt (rSq d a) ≠ 0 := (Real.sqrt_pos.mpr (rSq_pos hd a)).ne'
    exact (mul_eq_zero.mp hval.symm).resolve_left hrt
  apply Prod.ext
  · ext i; fin_cases i
    · exact hv_d0
    · exact hv_d1
  · funext a; exact hv_θ a

private lemma isThickenedTorus_phi : IsThickenedTorus 2 phi := by
  refine ⟨by norm_num, phi_contDiffOn, ?_, ?_, ?_⟩
  · intro d hd θ
    exact phi_mem_S5 (by simpa [Metric.mem_ball, dist_zero_right] using hd) θ
  · intro d hd d' hd' θ θ'
    have hd2 : ‖d‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hd
    have hd2' : ‖d'‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hd'
    constructor
    · intro h
      have hdeq : d = d' := by
        have := congrArg dCoord h
        rwa [dCoord_phi hd2 θ, dCoord_phi hd2' θ'] at this
      subst hdeq
      refine ⟨rfl, fun a => ?_⟩
      have hrt : Real.sqrt (rSq d a) ≠ 0 := (Real.sqrt_pos.mpr (rSq_pos hd2 a)).ne'
      have hc : Real.cos (θ a) = Real.cos (θ' a) :=
        mul_left_cancel₀ hrt (by simpa [phi_apply_zero] using congrArg (fun q : E6 => q (a, 0)) h)
      have hs : Real.sin (θ a) = Real.sin (θ' a) :=
        mul_left_cancel₀ hrt (by simpa [phi_apply_one] using congrArg (fun q : E6 => q (a, 1)) h)
      exact (cos_sin_eq_iff (θ a) (θ' a)).mp ⟨hc, hs⟩
    · rintro ⟨rfl, hθ⟩
      ext ⟨a, b⟩
      rcases (cos_sin_eq_iff (θ a) (θ' a)).mpr (hθ a) with ⟨hc, hs⟩
      fin_cases b
      · change phi (d, θ) (a, 0) = phi (d, θ') (a, 0); simp only [phi_apply_zero, hc]
      · change phi (d, θ) (a, 1) = phi (d, θ') (a, 1); simp only [phi_apply_one, hs]
  · intro d hd θ
    exact fderiv_phi_injective (by simpa [Metric.mem_ball, dist_zero_right] using hd) θ

/-! ### Tangent-space helper -/

private lemma fderiv_eq_zero_on_tangent {V : Set E6} {p : E6} {f : E6 → ℝ} {f' : E6 →L[ℝ] ℝ} {c : ℝ}
    (hp : p ∈ V) (hconst : ∀ q ∈ V, f q = c) (hf : HasFDerivAt f f' p) :
    ∀ v ∈ tangent V p, f' v = 0 := by
  have h0 : HasFDerivWithinAt f (0 : E6 →L[ℝ] ℝ) V p :=
    (hasFDerivWithinAt_const c p V).congr hconst (hconst p hp)
  have hcone : ∀ y ∈ tangentConeAt ℝ V p, f' y = 0 := fun y hy =>
    (hf.hasFDerivWithinAt.unique_on h0) hy
  intro v hv
  refine Submodule.span_induction (p := fun w _ => f' w = 0) hcone (map_zero f')
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun r x _ hx => by rw [map_smul, hx, smul_zero]) hv

/-! ### The three 4D Seifert volumes `V a` for `torusW phi (ρ a) a 0` -/

def rho : Fin 3 → ℝ := ![6 / 5, 7 / 5, 8 / 5]

private lemma rho_mem (a : Fin 3) : 1 < rho a ∧ rho a < 2 := by
  fin_cases a <;> dsimp only [rho] <;> norm_num

private lemma rho_inj : Function.Injective rho := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [rho]

def volW (a : Fin 3) : Set E6 :=
  {q | q ∈ S5 ∧ q (a, 1) = 0 ∧ 0 < q (a, 0) ∧ ‖dCoord q‖ ≤ rho a}

private lemma volW_eq_image (a : Fin 3) :
    volW a = phi '' ({d : Plane | ‖d‖ ≤ rho a} ×ˢ {θ : Fin 3 → ℝ | θ a = 0 ∧ ∀ b, θ b ∈ Set.Icc 0 (2 * Real.pi)}) := by
  ext q
  constructor
  · rintro ⟨hqS5, hq1, hq0, hqd⟩
    have hd2 : ‖dCoord q‖ < 2 := lt_of_le_of_lt hqd (rho_mem a).2
    have hr0 : radSq q 0 = rSq (dCoord q) 0 := by
      simp only [rSq, dCoord_apply_zero]; ring
    have hr1 : radSq q 1 = rSq (dCoord q) 1 := by
      simp only [rSq, dCoord_apply_one]; ring
    have hr2 : radSq q 2 = rSq (dCoord q) 2 := by
      have hS5 := (mem_S5_iff q).mp hqS5
      rw [normSq6_eq_radSq, hr0, hr1] at hS5
      have hsum := rSq_sum (dCoord q)
      linarith
    have hr : ∀ b : Fin 3, radSq q b = rSq (dCoord q) b := fun b => by
      fin_cases b
      · exact hr0
      · exact hr1
      · exact hr2
    have hex_ang : ∀ b : Fin 3, ∃ t ∈ Set.Icc 0 (2 * Real.pi),
        q (b, 0) = Real.sqrt (rSq (dCoord q) b) * Real.cos t ∧
        q (b, 1) = Real.sqrt (rSq (dCoord q) b) * Real.sin t := by
      intro b
      let r := Real.sqrt (rSq (dCoord q) b)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (rSq_pos hd2 b)
      have hsq : (q (b, 0) / r) ^ 2 + (q (b, 1) / r) ^ 2 = 1 := by
        have hrb : q (b, 0) ^ 2 + q (b, 1) ^ 2 = r ^ 2 := by
          rw [Real.sq_sqrt (rSq_pos hd2 b).le]; exact hr b
        field_simp [hr_pos.ne']
        exact hrb
      let z : ℂ := ⟨q (b, 0) / r, q (b, 1) / r⟩
      have hz_norm : ‖z‖ = 1 := by
        rw [Complex.norm_def, Real.sqrt_eq_one]
        simpa [Complex.normSq_apply, sq] using hsq
      let α := Complex.arg z
      let t := if 0 ≤ α then α else α + 2 * Real.pi
      have ht_mem : t ∈ Set.Icc 0 (2 * Real.pi) := by
        have hlt := Complex.neg_pi_lt_arg z
        have hle := Complex.arg_le_pi z
        dsimp only [t]
        split_ifs with hα
        · exact ⟨hα, by linarith [Real.pi_pos]⟩
        · push Not at hα
          exact ⟨by linarith, by linarith⟩
      have hcos : Real.cos t = q (b, 0) / r := by
        have h1 : Real.cos α = q (b, 0) / r := by
          have := Complex.cos_arg (x := z) (by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm)
          simpa [hz_norm, z] using this
        dsimp only [t]; split_ifs
        · exact h1
        · rw [Real.cos_add_two_pi]; exact h1
      have hsin : Real.sin t = q (b, 1) / r := by
        have h1 : Real.sin α = q (b, 1) / r := by
          have := Complex.sin_arg z
          simpa [hz_norm, z] using this
        dsimp only [t]; split_ifs
        · exact h1
        · rw [Real.sin_add_two_pi]; exact h1
      refine ⟨t, ht_mem, ?_, ?_⟩
      · rw [hcos]; exact (mul_div_cancel₀ _ hr_pos.ne').symm
      · rw [hsin]; exact (mul_div_cancel₀ _ hr_pos.ne').symm
    choose θ0 hθ0_mem hθ0_c hθ0_s using hex_ang
    let θ : Fin 3 → ℝ := Function.update θ0 a 0
    refine ⟨(dCoord q, θ), ⟨hqd, Function.update_self a 0 θ0, fun b => ?_⟩, ?_⟩
    · dsimp only [θ]
      by_cases hba : b = a
      · subst hba; rw [Function.update_self]; exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
      · rw [Function.update_of_ne hba]; exact hθ0_mem b
    · ext ⟨b, c⟩
      by_cases hba : b = a
      · subst hba
        fin_cases c
        · change phi (dCoord q, θ) (b, 0) = q (b, 0)
          simp only [phi_apply_zero, θ, Function.update_self, Real.cos_zero, mul_one]
          have hsq : q (b, 0) ^ 2 = rSq (dCoord q) b := by
            have := hr b; simp only [radSq, hq1, zero_pow two_ne_zero, add_zero] at this; exact this
          rw [← hsq, Real.sqrt_sq hq0.le]
        · change phi (dCoord q, θ) (b, 1) = q (b, 1)
          simp only [phi_apply_one, θ, Function.update_self, Real.sin_zero, mul_zero, hq1]
      · fin_cases c
        · change phi (dCoord q, θ) (b, 0) = q (b, 0)
          simp only [phi_apply_zero, θ, Function.update_of_ne hba]; exact (hθ0_c b).symm
        · change phi (dCoord q, θ) (b, 1) = q (b, 1)
          simp only [phi_apply_one, θ, Function.update_of_ne hba]; exact (hθ0_s b).symm
  · rintro ⟨⟨d, θ⟩, ⟨hd, hθa, _⟩, rfl⟩
    dsimp only at hd hθa
    have hd2 : ‖d‖ < 2 := lt_of_le_of_lt hd (rho_mem a).2
    refine ⟨phi_mem_S5 hd2 θ, ?_, ?_, ?_⟩
    · change phi (d, θ) (a, 1) = 0; simp [phi_apply_one, hθa]
    · change 0 < phi (d, θ) (a, 0)
      simp only [phi_apply_zero, hθa, Real.cos_zero, mul_one]
      exact Real.sqrt_pos.mpr (rSq_pos hd2 a)
    · rw [dCoord_phi hd2 θ]; exact hd

private lemma torusW_eq (a : Fin 3) :
    torusW phi (rho a) a 0 = {q | q ∈ S5 ∧ q (a, 1) = 0 ∧ 0 < q (a, 0) ∧ ‖dCoord q‖ = rho a} := by
  ext q
  constructor
  · rintro ⟨d, θ, hd, hθa, rfl⟩
    have hd2 : ‖d‖ < 2 := by rw [hd]; exact (rho_mem a).2
    refine ⟨phi_mem_S5 hd2 θ, ?_, ?_, ?_⟩
    · simp [phi_apply_one, hθa]
    · simp only [phi_apply_zero, hθa, Real.cos_zero, mul_one]
      exact Real.sqrt_pos.mpr (rSq_pos hd2 a)
    · rw [dCoord_phi hd2 θ]; exact hd
  · rintro ⟨hqS5, hq1, hq0, hqd⟩
    have hmem : q ∈ volW a := ⟨hqS5, hq1, hq0, hqd.le⟩
    rw [volW_eq_image] at hmem
    rcases hmem with ⟨⟨d, θ⟩, ⟨hd, hθa, _⟩, rfl⟩
    have hd2 : ‖d‖ < 2 := lt_of_le_of_lt hd (rho_mem a).2
    rw [dCoord_phi hd2 θ] at hqd
    exact ⟨d, θ, hqd, hθa, rfl⟩

private lemma isCompact_volW (a : Fin 3) : IsCompact (volW a) := by
  rw [volW_eq_image]
  let S1 : Set Plane := Metric.closedBall 0 (rho a)
  let S2 : Set (Fin 3 → ℝ) := Set.univ.pi fun b => if b = a then {0} else Set.Icc 0 (2 * Real.pi)
  have hS1 : S1 = {d : Plane | ‖d‖ ≤ rho a} := by ext d; simp [S1, Metric.mem_closedBall, dist_zero_right]
  have hS2 : S2 = {θ : Fin 3 → ℝ | θ a = 0 ∧ ∀ b, θ b ∈ Set.Icc 0 (2 * Real.pi)} := by
    ext θ; simp only [S2, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_setOf_eq]
    constructor
    · intro h
      refine ⟨by simpa using h a, fun b => ?_⟩
      by_cases hba : b = a
      · subst hba; have h0 : θ b = 0 := by simpa using h b
        rw [h0]; exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
      · simpa [hba] using h b
    · rintro ⟨ha, hall⟩ b
      by_cases hba : b = a
      · subst hba; simpa using ha
      · simpa [hba] using hall b
  rw [← hS1, ← hS2]
  have hc1 : IsCompact S1 := isCompact_closedBall 0 (rho a)
  have hc2 : IsCompact S2 := isCompact_univ_pi fun b => by
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte]; exact isCompact_singleton
    · simp only [hba, ↓reduceIte]; exact isCompact_Icc
  have hsub : S1 ×ˢ S2 ⊆ Metric.ball (0 : Plane) 2 ×ˢ Set.univ := fun p hp => by
    refine ⟨?_, trivial⟩
    have h1 : ‖p.1‖ ≤ rho a := by simpa [S1, Metric.mem_closedBall, dist_zero_right] using hp.1
    simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt h1 (rho_mem a).2
  exact (hc1.prod hc2).image_of_continuousOn (phi_contDiffOn.continuousOn.mono hsub)

private lemma isConnected_volW (a : Fin 3) : IsConnected (volW a) := by
  rw [volW_eq_image]
  let S1 : Set Plane := Metric.closedBall 0 (rho a)
  let S2 : Set (Fin 3 → ℝ) := Set.univ.pi fun b => if b = a then {0} else Set.Icc 0 (2 * Real.pi)
  have hS1 : S1 = {d : Plane | ‖d‖ ≤ rho a} := by ext d; simp [S1, Metric.mem_closedBall, dist_zero_right]
  have hS2 : S2 = {θ : Fin 3 → ℝ | θ a = 0 ∧ ∀ b, θ b ∈ Set.Icc 0 (2 * Real.pi)} := by
    ext θ; simp only [S2, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_setOf_eq]
    constructor
    · intro h
      refine ⟨by simpa using h a, fun b => ?_⟩
      by_cases hba : b = a
      · subst hba; have h0 : θ b = 0 := by simpa using h b
        rw [h0]; exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
      · simpa [hba] using h b
    · rintro ⟨ha, hall⟩ b
      by_cases hba : b = a
      · subst hba; simpa using ha
      · simpa [hba] using hall b
  rw [← hS1, ← hS2]
  have hconn1 : IsConnected S1 :=
    (convex_closedBall (0 : Plane) (rho a)).isConnected
      ⟨0, Metric.mem_closedBall_self (by linarith [(rho_mem a).1])⟩
  have hconn2 : IsConnected S2 := isConnected_univ_pi.mpr fun b => by
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte]; exact isConnected_singleton
    · simp only [hba, ↓reduceIte]
      exact (convex_Icc (0 : ℝ) (2 * Real.pi)).isConnected ⟨0, le_rfl, by linarith [Real.pi_pos]⟩
  have hsub : S1 ×ˢ S2 ⊆ Metric.ball (0 : Plane) 2 ×ˢ Set.univ := fun p hp => by
    refine ⟨?_, trivial⟩
    have h1 : ‖p.1‖ ≤ rho a := by simpa [S1, Metric.mem_closedBall, dist_zero_right] using hp.1
    simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt h1 (rho_mem a).2
  exact (hconn1.prod hconn2).image phi (phi_contDiffOn.continuousOn.mono hsub)

private lemma isVolume_volW (a : Fin 3) : IsVolume 2 (volW a) (torusW phi (rho a) a 0) := by
  refine ⟨isCompact_volW a, isConnected_volW a, fun q hq => hq.1, ?_, ?_⟩
  · rw [torusW_eq a]; rintro q ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4.le⟩
  · intro p hp
    let U : Set E6 := {q | 0 < q (a, 0)}
    let g : E6 → Fin 2 → ℝ := fun q => ![normSq6 q - 1, q (a, 1)]
    let h : E6 → ℝ := fun q => (rho a) ^ 2 - ‖dCoord q‖ ^ 2
    have hU_open : IsOpen U := isOpen_lt continuous_const (proj6 (a, 0)).continuous
    have hpU : p ∈ U := hp.2.2.1
    have hg_smooth : ContDiff ℝ smoothOrd g := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact (ContDiff.sum fun ij _ => ((proj6 ij).contDiff.pow 2)).sub contDiff_const
      · exact (proj6 (a, 1)).contDiff
    have hh_eq : h = fun q => (rho a) ^ 2 - ((20 * (radSq q 0 - 1 / 3)) ^ 2 + (20 * (radSq q 1 - 1 / 3)) ^ 2) := by
      funext q; simp only [h, norm_dCoord_sq]
    have hh_smooth : ContDiff ℝ smoothOrd h := by
      rw [hh_eq]
      have hrad : ∀ b : Fin 3, ContDiff ℝ smoothOrd (fun q : E6 => radSq q b) := fun b =>
        ((proj6 (b, 0)).contDiff.pow 2).add ((proj6 (b, 1)).contDiff.pow 2)
      exact contDiff_const.sub
        ((((contDiff_const.mul ((hrad 0).sub contDiff_const)).pow 2)).add
         (((contDiff_const.mul ((hrad 1).sub contDiff_const)).pow 2)))
    refine ⟨U, g, h, hU_open, hpU, hg_smooth.contDiffOn, hh_smooth.contDiffOn, ?_, ?_, ?_, ?_⟩
    · ext q
      simp only [Set.mem_inter_iff, volW, U, g, h, Set.mem_setOf_eq, mem_S5_iff]
      have hrho_pos : 0 ≤ rho a := by linarith [(rho_mem a).1]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, _⟩
        refine ⟨h3, ?_, ?_⟩
        · ext i; fin_cases i <;> simp [h1, h2]
        · nlinarith [norm_nonneg (dCoord q)]
      · rintro ⟨h3, hg0, hh0⟩
        have h1 : normSq6 q = 1 := by have := congrFun hg0 0; dsimp at this; linarith
        have h2 : q (a, 1) = 0 := by have := congrFun hg0 1; simpa using this
        have h4 : ‖dCoord q‖ ≤ rho a := by nlinarith [norm_nonneg (dCoord q)]
        exact ⟨⟨h1, h2, h3, h4⟩, h3⟩
    · ext q
      rw [torusW_eq a]
      simp only [Set.mem_inter_iff, U, g, h, Set.mem_setOf_eq, mem_S5_iff]
      have hrho_pos : 0 ≤ rho a := by linarith [(rho_mem a).1]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, _⟩
        refine ⟨h3, ?_, ?_⟩
        · ext i; fin_cases i <;> simp [h1, h2]
        · rw [h4]; ring
      · rintro ⟨h3, hg0, hh0⟩
        have h1 : normSq6 q = 1 := by have := congrFun hg0 0; dsimp at this; linarith
        have h2 : q (a, 1) = 0 := by have := congrFun hg0 1; simpa using this
        have h4 : ‖dCoord q‖ = rho a := by nlinarith [norm_nonneg (dCoord q)]
        exact ⟨⟨h1, h2, h3, h4⟩, h3⟩
    · -- Surjectivity of fderiv ℝ g q on volW a
      rintro q ⟨⟨hqS5, hq1, hq0, _⟩, _⟩
      have hg_fderiv : ∀ v : E6, fderiv ℝ g q v =
          ![∑ ij : Fin 3 × Fin 2, 2 * q ij * v ij, v (a, 1)] := by
        have hg0 : HasFDerivAt (fun x : E6 => g x 0)
            (∑ ij : Fin 3 × Fin 2, (2 * q ij) • proj6 ij) q :=
          (hasFDerivAt_normSq6 q).sub_const 1
        have hg1 : HasFDerivAt (fun x : E6 => g x 1) (proj6 (a, 1)) q :=
          hasFDerivAt_proj6 (a, 1) q
        have hgf : HasFDerivAt g (ContinuousLinearMap.pi fun i : Fin 2 =>
            match i with
            | 0 => ∑ ij : Fin 3 × Fin 2, (2 * q ij) • proj6 ij
            | 1 => proj6 (a, 1)) q := by
          rw [hasFDerivAt_pi]
          intro i; fin_cases i
          · exact hg0
          · exact hg1
        intro v
        rw [hgf.fderiv]
        ext i; fin_cases i
        · simp [ContinuousLinearMap.sum_apply, proj6, smul_eq_mul, mul_assoc]
        · simp [proj6]
      intro y
      let v : E6 := (y 0 / (2 * q (a, 0))) • EuclideanSpace.single (a, 0) 1 +
        (y 1) • EuclideanSpace.single (a, 1) 1
      refine ⟨v, ?_⟩
      rw [hg_fderiv v]
      have hsum : ∑ ij : Fin 3 × Fin 2, 2 * q ij * v ij = y 0 := by
        have hv_apply : ∀ ij : Fin 3 × Fin 2, v ij =
            (if ij = (a, 0) then y 0 / (2 * q (a, 0)) else 0) +
            (if ij = (a, 1) then y 1 else 0) := fun ij => by
          simp only [v, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul,
            mul_ite, mul_one, mul_zero]
        simp only [hv_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hq1]
        have hq0_ne : 2 * q (a, 0) ≠ 0 := by linarith
        field_simp [hq0_ne]; ring
      have hv1 : v (a, 1) = y 1 := by
        simp [v, EuclideanSpace.single_apply]
      ext i; fin_cases i
      · simpa using hsum
      · simpa using hv1
    · -- Surjectivity of (fderiv g q, fderiv h q) on torusW
      rintro q ⟨hqB, _⟩
      rw [torusW_eq a] at hqB
      rcases hqB with ⟨hqS5, hq1, hq0, hqd⟩
      have hd2 : ‖dCoord q‖ < 2 := by rw [hqd]; exact (rho_mem a).2
      have hrad : ∀ b : Fin 3, 0 < radSq q b := by
        have hr0 : radSq q 0 = rSq (dCoord q) 0 := by simp [rSq, dCoord_apply_zero]
        have hr1 : radSq q 1 = rSq (dCoord q) 1 := by simp [rSq, dCoord_apply_one]
        have hr2 : radSq q 2 = rSq (dCoord q) 2 := by
          have hS5 := (mem_S5_iff q).mp hqS5
          rw [normSq6_eq_radSq, hr0, hr1] at hS5
          have hsum := rSq_sum (dCoord q)
          linarith
        intro b; fin_cases b
        · change 0 < radSq q 0; rw [hr0]; exact rSq_pos hd2 0
        · change 0 < radSq q 1; rw [hr1]; exact rSq_pos hd2 1
        · change 0 < radSq q 2; rw [hr2]; exact rSq_pos hd2 2
      have hg_fderiv : ∀ v : E6, fderiv ℝ g q v =
          ![∑ ij : Fin 3 × Fin 2, 2 * q ij * v ij, v (a, 1)] := by
        have hgf : HasFDerivAt g (ContinuousLinearMap.pi fun i : Fin 2 =>
            match i with
            | 0 => ∑ ij : Fin 3 × Fin 2, (2 * q ij) • proj6 ij
            | 1 => proj6 (a, 1)) q := by
          rw [hasFDerivAt_pi]; intro i; fin_cases i
          · exact (hasFDerivAt_normSq6 q).sub_const 1
          · exact hasFDerivAt_proj6 (a, 1) q
        intro v; rw [hgf.fderiv]; ext i; fin_cases i
        · simp [ContinuousLinearMap.sum_apply, proj6, smul_eq_mul, mul_assoc]
        · simp [proj6]
      have hh_fderiv : ∀ v : E6, fderiv ℝ h q v =
          -40 * dCoord q 0 * (2 * q (0, 0) * v (0, 0) + 2 * q (0, 1) * v (0, 1)) -
           40 * dCoord q 1 * (2 * q (1, 0) * v (1, 0) + 2 * q (1, 1) * v (1, 1)) := by
        have hd0_f : HasFDerivAt (fun x : E6 => (20 * (radSq x 0 - 1 / 3)) ^ 2)
            ((2 * dCoord q 0) • ((20 : ℝ) • ((2 * q (0, 0)) • proj6 (0, 0) +
              (2 * q (0, 1)) • proj6 (0, 1)))) q := by
          have h1 := ((hasFDerivAt_radSq 0 q).sub_const (1 / 3)).const_mul 20
          have h2 := h1.mul h1
          have heq : (fun x : E6 => (20 * (radSq x 0 - 1 / 3)) ^ 2) =
              fun x => (20 * (radSq x 0 - 1 / 3)) * (20 * (radSq x 0 - 1 / 3)) := funext fun x => sq _
          rw [heq]
          have hderiv : (20 * (radSq q 0 - 1 / 3)) • ((20 : ℝ) • ((2 * q (0, 0)) • proj6 (0, 0) +
              (2 * q (0, 1)) • proj6 (0, 1))) +
              (20 * (radSq q 0 - 1 / 3)) • ((20 : ℝ) • ((2 * q (0, 0)) • proj6 (0, 0) +
              (2 * q (0, 1)) • proj6 (0, 1))) =
              (2 * dCoord q 0) • ((20 : ℝ) • ((2 * q (0, 0)) • proj6 (0, 0) +
              (2 * q (0, 1)) • proj6 (0, 1))) := by
            rw [← add_smul, ← two_mul, dCoord_apply_zero]
          rwa [hderiv] at h2
        have hd1_f : HasFDerivAt (fun x : E6 => (20 * (radSq x 1 - 1 / 3)) ^ 2)
            ((2 * dCoord q 1) • ((20 : ℝ) • ((2 * q (1, 0)) • proj6 (1, 0) +
              (2 * q (1, 1)) • proj6 (1, 1)))) q := by
          have h1 := ((hasFDerivAt_radSq 1 q).sub_const (1 / 3)).const_mul 20
          have h2 := h1.mul h1
          have heq : (fun x : E6 => (20 * (radSq x 1 - 1 / 3)) ^ 2) =
              fun x => (20 * (radSq x 1 - 1 / 3)) * (20 * (radSq x 1 - 1 / 3)) := funext fun x => sq _
          rw [heq]
          have hderiv : (20 * (radSq q 1 - 1 / 3)) • ((20 : ℝ) • ((2 * q (1, 0)) • proj6 (1, 0) +
              (2 * q (1, 1)) • proj6 (1, 1))) +
              (20 * (radSq q 1 - 1 / 3)) • ((20 : ℝ) • ((2 * q (1, 0)) • proj6 (1, 0) +
              (2 * q (1, 1)) • proj6 (1, 1))) =
              (2 * dCoord q 1) • ((20 : ℝ) • ((2 * q (1, 0)) • proj6 (1, 0) +
              (2 * q (1, 1)) • proj6 (1, 1))) := by
            rw [← add_smul, ← two_mul, dCoord_apply_one]
          rwa [hderiv] at h2
        have hh_f : HasFDerivAt h (0 -
            ((2 * dCoord q 0) • ((20 : ℝ) • ((2 * q (0, 0)) • proj6 (0, 0) + (2 * q (0, 1)) • proj6 (0, 1))) +
             (2 * dCoord q 1) • ((20 : ℝ) • ((2 * q (1, 0)) • proj6 (1, 0) + (2 * q (1, 1)) • proj6 (1, 1))))) q := by
          have hsub := (hasFDerivAt_const ((rho a) ^ 2) q).sub (hd0_f.add hd1_f)
          have hfun : h = (fun _ : E6 => (rho a) ^ 2) -
              ((fun x : E6 => (20 * (radSq x 0 - 1 / 3)) ^ 2) + fun x : E6 => (20 * (radSq x 1 - 1 / 3)) ^ 2) := by
            funext x; exact congrFun hh_eq x
          rwa [← hfun] at hsub
        intro v
        rw [hh_f.fderiv]
        simp [proj6, smul_eq_mul]; ring
      -- Radial test vectors u b supported on block b
      let u : Fin 3 → E6 := fun b =>
        q (b, 0) • EuclideanSpace.single (b, 0) 1 + q (b, 1) • EuclideanSpace.single (b, 1) 1
      have hu_a1 : ∀ b : Fin 3, u b (a, 1) = 0 := by
        intro b
        by_cases hba : b = a
        · subst hba; simp [u, EuclideanSpace.single_apply, hq1]
        · simp [u, EuclideanSpace.single_apply, hba]
      have hu_g0 : ∀ b : Fin 3, ∑ ij : Fin 3 × Fin 2, 2 * q ij * u b ij = 2 * radSq q b := by
        intro b
        have hub : ∀ ij : Fin 3 × Fin 2, u b ij =
            (if ij = (b, 0) then q (b, 0) else 0) + (if ij = (b, 1) then q (b, 1) else 0) := fun ij => by
          simp [u, EuclideanSpace.single_apply, mul_ite]
        simp only [hub, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, radSq]
        ring
      have hu_h0 : fderiv ℝ h q (u 0) = -80 * dCoord q 0 * radSq q 0 := by
        rw [hh_fderiv (u 0)]
        simp [u, EuclideanSpace.single_apply, radSq]; ring
      have hu_h1 : fderiv ℝ h q (u 1) = -80 * dCoord q 1 * radSq q 1 := by
        rw [hh_fderiv (u 1)]
        simp [u, EuclideanSpace.single_apply, radSq]; ring
      have hu_h2 : fderiv ℝ h q (u 2) = 0 := by
        rw [hh_fderiv (u 2)]
        simp [u, EuclideanSpace.single_apply]
      let w1 : E6 := EuclideanSpace.single (a, 1) 1
      have hw1_g0 : ∑ ij : Fin 3 × Fin 2, 2 * q ij * w1 ij = 0 := by
        have hw : ∀ ij : Fin 3 × Fin 2, w1 ij = if ij = (a, 1) then 1 else 0 := fun ij => by
          simp [w1, EuclideanSpace.single_apply]
        simp [hw, mul_ite, hq1]
      have hw1_h : fderiv ℝ h q w1 = 0 := by
        rw [hh_fderiv w1]
        have h00 : w1 (0, 0) = 0 := by simp [w1, EuclideanSpace.single_apply]
        have h10 : w1 (1, 0) = 0 := by simp [w1, EuclideanSpace.single_apply]
        have h01 : q (0, 1) * w1 (0, 1) = 0 := by
          by_cases ha : a = 0
          · subst ha; simp [hq1]
          · simp [w1, EuclideanSpace.single_apply, ha]
        have h11 : q (1, 1) * w1 (1, 1) = 0 := by
          by_cases ha : a = 1
          · subst ha; simp [hq1]
          · simp [w1, EuclideanSpace.single_apply, ha]
        rw [h00, h10]
        linear_combination -80 * dCoord q 0 * h01 - 80 * dCoord q 1 * h11
      have hne01 : dCoord q 0 ≠ 0 ∨ dCoord q 1 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have h0 : ‖dCoord q‖ ^ 2 = 0 := by
          rw [norm_dCoord_sq, ← dCoord_apply_zero, ← dCoord_apply_one, hboth.1, hboth.2]; norm_num
        rw [hqd] at h0
        nlinarith [(rho_mem a).1]
      rintro ⟨y, z⟩
      rcases hne01 with hd0_ne | hd1_ne
      · let c0 : ℝ := z / (-80 * dCoord q 0 * radSq q 0)
        let c2 : ℝ := (y 0 - c0 * (2 * radSq q 0)) / (2 * radSq q 2)
        let v : E6 := c2 • u 2 + y 1 • w1 + c0 • u 0
        refine ⟨v, ?_⟩
        apply Prod.ext
        · dsimp only
          rw [map_add, map_add, map_smul, map_smul, map_smul, hg_fderiv, hg_fderiv, hg_fderiv]
          ext i; fin_cases i
          · change (c2 • ![∑ ij, 2 * q ij * u 2 ij, u 2 (a, 1)] +
                y 1 • ![∑ ij, 2 * q ij * w1 ij, w1 (a, 1)] +
                c0 • ![∑ ij, 2 * q ij * u 0 ij, u 0 (a, 1)]) 0 = y 0
            simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, hu_g0, hw1_g0, smul_eq_mul,
              mul_zero, add_zero]
            have hr2_ne : 2 * radSq q 2 ≠ 0 := by linarith [hrad 2]
            dsimp only [c2]; rw [div_mul_cancel₀ _ hr2_ne]; ring
          · change (c2 • ![∑ ij, 2 * q ij * u 2 ij, u 2 (a, 1)] +
                y 1 • ![∑ ij, 2 * q ij * w1 ij, w1 (a, 1)] +
                c0 • ![∑ ij, 2 * q ij * u 0 ij, u 0 (a, 1)]) 1 = y 1
            simp [hu_a1, w1, EuclideanSpace.single_apply]
        · dsimp only
          rw [map_add, map_add, map_smul, map_smul, map_smul, hu_h2, hw1_h, hu_h0]
          simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
          have hden : -80 * dCoord q 0 * radSq q 0 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) hd0_ne) (hrad 0).ne'
          dsimp only [c0]; exact div_mul_cancel₀ _ hden
      · let c1 : ℝ := z / (-80 * dCoord q 1 * radSq q 1)
        let c2 : ℝ := (y 0 - c1 * (2 * radSq q 1)) / (2 * radSq q 2)
        let v : E6 := c2 • u 2 + y 1 • w1 + c1 • u 1
        refine ⟨v, ?_⟩
        apply Prod.ext
        · dsimp only
          rw [map_add, map_add, map_smul, map_smul, map_smul, hg_fderiv, hg_fderiv, hg_fderiv]
          ext i; fin_cases i
          · change (c2 • ![∑ ij, 2 * q ij * u 2 ij, u 2 (a, 1)] +
                y 1 • ![∑ ij, 2 * q ij * w1 ij, w1 (a, 1)] +
                c1 • ![∑ ij, 2 * q ij * u 1 ij, u 1 (a, 1)]) 0 = y 0
            simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, hu_g0, hw1_g0, smul_eq_mul,
              mul_zero, add_zero]
            have hr2_ne : 2 * radSq q 2 ≠ 0 := by linarith [hrad 2]
            dsimp only [c2]; rw [div_mul_cancel₀ _ hr2_ne]; ring
          · change (c2 • ![∑ ij, 2 * q ij * u 2 ij, u 2 (a, 1)] +
                y 1 • ![∑ ij, 2 * q ij * w1 ij, w1 (a, 1)] +
                c1 • ![∑ ij, 2 * q ij * u 1 ij, u 1 (a, 1)]) 1 = y 1
            simp [hu_a1, w1, EuclideanSpace.single_apply]
        · dsimp only
          rw [map_add, map_add, map_smul, map_smul, map_smul, hu_h2, hw1_h, hu_h1]
          simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
          have hden : -80 * dCoord q 1 * radSq q 1 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) hd1_ne) (hrad 1).ne'
          dsimp only [c1]; exact div_mul_cancel₀ _ hden

def normalW (a : Fin 3) : E6 → E6 := fun _ => EuclideanSpace.single (a, 1) 1

private lemma isSeifert4_volW (a : Fin 3) :
    IsSeifert4 (volW a) (torusW phi (rho a) a 0) (normalW a) := by
  refine ⟨isVolume_volW a, continuousOn_const, ?_⟩
  intro p hp
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun x : E6 => x (a, 1)) h0
    simp [normalW, EuclideanSpace.single_apply] at this
  · rw [normalW, EuclideanSpace.inner_single_left]
    simp [hp.2.1]
  · intro v hv
    rw [normalW, EuclideanSpace.inner_single_left]
    simp only [one_mul, starRingEnd_apply, star_trivial]
    exact fderiv_eq_zero_on_tangent hp (fun q hq => hq.2.1) (hasFDerivAt_proj6 (a, 1) p) v hv

/-! ### The 3D Seifert volume `volU` for `torusU phi π` -/

def volU : Set E6 :=
  {q | q ∈ S5 ∧ q (2, 1) = 0 ∧ q (2, 0) < 0 ∧ radSq q 1 = 1 / 3 ∧ radSq q 0 ≤ 1 / 3}

def paramU (p : Plane × ℝ) : E6 :=
  WithLp.toLp 2 fun ij : Fin 3 × Fin 2 =>
    match ij with
    | (0, 0) => p.1 0
    | (0, 1) => p.1 1
    | (1, 0) => Real.sqrt (1 / 3) * Real.cos p.2
    | (1, 1) => Real.sqrt (1 / 3) * Real.sin p.2
    | (2, 0) => -Real.sqrt (2 / 3 - ((p.1 0) ^ 2 + (p.1 1) ^ 2))
    | (2, 1) => 0

private lemma volU_eq_image :
    volU = paramU '' (Metric.closedBall (0 : Plane) (Real.sqrt (1 / 3)) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
  ext q
  constructor
  · rintro ⟨hqS5, hq21, hq20, hq1, hq0⟩
    let d0 : Plane := WithLp.toLp 2 ![q (0, 0), q (0, 1)]
    have hd0_sq : ‖d0‖ ^ 2 = radSq q 0 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [d0, radSq, Real.norm_eq_abs, sq_abs]
    have hd0_mem : d0 ∈ Metric.closedBall (0 : Plane) (Real.sqrt (1 / 3)) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖d0‖ ^ 2 ≤ (Real.sqrt (1 / 3)) ^ 2 := by
        rw [hd0_sq, Real.sq_sqrt (by norm_num)]; exact hq0
      nlinarith [norm_nonneg d0, Real.sqrt_nonneg (1 / 3)]
    let r1 := Real.sqrt (1 / 3)
    have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr (by norm_num)
    have hsq1 : (q (1, 0) / r1) ^ 2 + (q (1, 1) / r1) ^ 2 = 1 := by
      have hrb : q (1, 0) ^ 2 + q (1, 1) ^ 2 = r1 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; exact hq1
      field_simp [hr1_pos.ne']; exact hrb
    let z : ℂ := ⟨q (1, 0) / r1, q (1, 1) / r1⟩
    have hz_norm : ‖z‖ = 1 := by
      rw [Complex.norm_def, Real.sqrt_eq_one]
      simpa [Complex.normSq_apply, sq] using hsq1
    let α := Complex.arg z
    let t := if 0 ≤ α then α else α + 2 * Real.pi
    have ht_mem : t ∈ Set.Icc 0 (2 * Real.pi) := by
      have hlt := Complex.neg_pi_lt_arg z
      have hle := Complex.arg_le_pi z
      dsimp only [t]; split_ifs with hα
      · exact ⟨hα, by linarith [Real.pi_pos]⟩
      · push Not at hα; exact ⟨by linarith, by linarith⟩
    have hcos : r1 * Real.cos t = q (1, 0) := by
      have h1 : Real.cos α = q (1, 0) / r1 := by
        have := Complex.cos_arg (x := z) (by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm)
        simpa [hz_norm, z] using this
      have hc : Real.cos t = q (1, 0) / r1 := by
        dsimp only [t]; split_ifs
        · exact h1
        · rw [Real.cos_add_two_pi]; exact h1
      rw [hc]; field_simp [hr1_pos.ne']
    have hsin : r1 * Real.sin t = q (1, 1) := by
      have h1 : Real.sin α = q (1, 1) / r1 := by
        have := Complex.sin_arg z; simpa [hz_norm, z] using this
      have hs : Real.sin t = q (1, 1) / r1 := by
        dsimp only [t]; split_ifs
        · exact h1
        · rw [Real.sin_add_two_pi]; exact h1
      rw [hs]; field_simp [hr1_pos.ne']
    refine ⟨(d0, t), ⟨hd0_mem, ht_mem⟩, ?_⟩
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · rfl
    · rfl
    · exact hcos
    · exact hsin
    · change -Real.sqrt (2 / 3 - ((q (0, 0)) ^ 2 + (q (0, 1)) ^ 2)) = q (2, 0)
      have hS5 := (mem_S5_iff q).mp hqS5
      rw [normSq6_eq_radSq, hq1] at hS5
      have hq20_sq : 2 / 3 - ((q (0, 0)) ^ 2 + (q (0, 1)) ^ 2) = (-q (2, 0)) ^ 2 := by
        simp only [radSq, hq21] at hS5; linarith
      rw [hq20_sq, Real.sqrt_sq (by linarith)]; ring
    · exact hq21.symm
  · rintro ⟨⟨d0, t⟩, ⟨hd0, _⟩, rfl⟩
    have hd0_sq : (d0 0) ^ 2 + (d0 1) ^ 2 ≤ 1 / 3 := by
      have h1 : ‖d0‖ ≤ Real.sqrt (1 / 3) := by simpa [Metric.mem_closedBall, dist_zero_right] using hd0
      have h2 : ‖d0‖ ^ 2 ≤ (Real.sqrt (1 / 3)) ^ 2 := by nlinarith [norm_nonneg d0, Real.sqrt_nonneg (1 / 3)]
      rw [Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    have h23 : 0 < 2 / 3 - ((d0 0) ^ 2 + (d0 1) ^ 2) := by linarith
    refine ⟨?_, rfl, ?_, ?_, hd0_sq⟩
    · rw [mem_S5_iff, normSq6_eq_radSq]
      have hr0 : radSq (paramU (d0, t)) 0 = (d0 0) ^ 2 + (d0 1) ^ 2 := rfl
      have hr1 : radSq (paramU (d0, t)) 1 = 1 / 3 := by
        change (Real.sqrt (1 / 3) * Real.cos t) ^ 2 + (Real.sqrt (1 / 3) * Real.sin t) ^ 2 = 1 / 3
        calc _ = (Real.sqrt (1 / 3)) ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
          _ = (1 / 3) * 1 := by rw [Real.sq_sqrt (by norm_num), Real.cos_sq_add_sin_sq]
          _ = 1 / 3 := mul_one _
      have hr2 : radSq (paramU (d0, t)) 2 = 2 / 3 - ((d0 0) ^ 2 + (d0 1) ^ 2) := by
        change (-Real.sqrt (2 / 3 - ((d0 0) ^ 2 + (d0 1) ^ 2))) ^ 2 + 0 ^ 2 = _
        rw [neg_sq, Real.sq_sqrt h23.le]; ring
      rw [hr0, hr1, hr2]; ring
    · change -Real.sqrt (2 / 3 - ((d0 0) ^ 2 + (d0 1) ^ 2)) < 0
      linarith [Real.sqrt_pos.mpr h23]
    · change (Real.sqrt (1 / 3) * Real.cos t) ^ 2 + (Real.sqrt (1 / 3) * Real.sin t) ^ 2 = 1 / 3
      calc _ = (Real.sqrt (1 / 3)) ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
        _ = (1 / 3) * 1 := by rw [Real.sq_sqrt (by norm_num), Real.cos_sq_add_sin_sq]
        _ = 1 / 3 := mul_one _

private lemma paramU_continuousOn :
    ContinuousOn paramU (Metric.closedBall (0 : Plane) (Real.sqrt (1 / 3)) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
  have hcont : Continuous paramU := by
    have heq : paramU = (EuclideanSpace.equiv (Fin 3 × Fin 2) ℝ).symm ∘ fun p : Plane × ℝ =>
        fun ij : Fin 3 × Fin 2 =>
          match ij with
          | (0, 0) => p.1 0
          | (0, 1) => p.1 1
          | (1, 0) => Real.sqrt (1 / 3) * Real.cos p.2
          | (1, 1) => Real.sqrt (1 / 3) * Real.sin p.2
          | (2, 0) => -Real.sqrt (2 / 3 - ((p.1 0) ^ 2 + (p.1 1) ^ 2))
          | (2, 1) => 0 := rfl
    rw [heq]
    refine (EuclideanSpace.equiv (Fin 3 × Fin 2) ℝ).symm.continuous.comp (continuous_pi fun ij => ?_)
    rcases ij with ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · exact (proj2 0).continuous.comp continuous_fst
    · exact (proj2 1).continuous.comp continuous_fst
    · exact continuous_const.mul (Real.continuous_cos.comp continuous_snd)
    · exact continuous_const.mul (Real.continuous_sin.comp continuous_snd)
    · exact (Real.continuous_sqrt.comp (continuous_const.sub
        ((((proj2 0).continuous.comp continuous_fst).pow 2).add
         (((proj2 1).continuous.comp continuous_fst).pow 2)))).neg
    · exact continuous_const
  exact hcont.continuousOn

private lemma torusU_eq :
    torusU phi Real.pi =
      {q | q ∈ S5 ∧ q (2, 1) = 0 ∧ q (2, 0) < 0 ∧ radSq q 1 = 1 / 3 ∧ radSq q 0 = 1 / 3} := by
  ext q
  constructor
  · rintro ⟨θ, hθ2, rfl⟩
    have hd0 : ‖(0 : Plane)‖ < 2 := by simp
    refine ⟨phi_mem_S5 hd0 θ, ?_, ?_, ?_, ?_⟩
    · simp [phi_apply_one, hθ2, Real.sin_pi]
    · simp only [phi_apply_zero, hθ2, Real.cos_pi, mul_neg_one, rSq, PiLp.zero_apply]
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 3 - (0 + 0) / 20)]
    · rw [radSq_phi hd0 θ 1]; simp [rSq]
    · rw [radSq_phi hd0 θ 0]; simp [rSq]
  · rintro ⟨hqS5, hq21, hq20, hq1, hq0⟩
    have hmem : q ∈ volU := ⟨hqS5, hq21, hq20, hq1, hq0.le⟩
    -- Recover θ 0, θ 1 from q(0,·), q(1,·)
    let r := Real.sqrt (1 / 3)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
    have hex : ∀ b : Fin 2, ∃ t : ℝ,
        q (b.castSucc, 0) = r * Real.cos t ∧ q (b.castSucc, 1) = r * Real.sin t := by
      intro b
      have hrb : q (b.castSucc, 0) ^ 2 + q (b.castSucc, 1) ^ 2 = r ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        fin_cases b
        · exact hq0
        · exact hq1
      have hsq : (q (b.castSucc, 0) / r) ^ 2 + (q (b.castSucc, 1) / r) ^ 2 = 1 := by
        field_simp [hr_pos.ne']; exact hrb
      let z : ℂ := ⟨q (b.castSucc, 0) / r, q (b.castSucc, 1) / r⟩
      have hz_norm : ‖z‖ = 1 := by
        rw [Complex.norm_def, Real.sqrt_eq_one]
        simpa [Complex.normSq_apply, sq] using hsq
      refine ⟨Complex.arg z, ?_, ?_⟩
      · have h1 := Complex.cos_arg (x := z) (by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm)
        simp only [hz_norm, div_one, z] at h1
        rw [h1]; field_simp [hr_pos.ne']
      · have h1 := Complex.sin_arg z
        simp only [hz_norm, div_one, z] at h1
        rw [h1]; field_simp [hr_pos.ne']
    obtain ⟨t0, ht0c, ht0s⟩ := hex 0
    obtain ⟨t1, ht1c, ht1s⟩ := hex 1
    refine ⟨![t0, t1, Real.pi], rfl, ?_⟩
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · simpa [phi_apply_zero, rSq, r] using ht0c
    · simpa [phi_apply_one, rSq, r] using ht0s
    · simpa [phi_apply_zero, rSq, r] using ht1c
    · simpa [phi_apply_one, rSq, r] using ht1s
    · change q (2, 0) = phi (0, ![t0, t1, Real.pi]) (2, 0)
      simp only [phi_apply_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Real.cos_pi, mul_neg_one, rSq, PiLp.zero_apply, add_zero, zero_div, sub_zero]
      have hS5 := (mem_S5_iff q).mp hqS5
      rw [normSq6_eq_radSq, hq0, hq1] at hS5
      have hq20_sq : (1 : ℝ) / 3 = (-q (2, 0)) ^ 2 := by
        simp only [radSq, hq21] at hS5; linarith
      rw [hq20_sq, Real.sqrt_sq (by linarith)]; ring
    · change q (2, 1) = phi (0, ![t0, t1, Real.pi]) (2, 1)
      simp [phi_apply_one, Real.sin_pi, hq21]

private lemma isVolume_volU : IsVolume 3 volU (torusU phi Real.pi) := by
  have hcomp : IsCompact volU := by
    rw [volU_eq_image]
    exact ((isCompact_closedBall 0 (Real.sqrt (1 / 3))).prod isCompact_Icc).image_of_continuousOn
      paramU_continuousOn
  have hconn : IsConnected volU := by
    rw [volU_eq_image]
    have hc1 : IsConnected (Metric.closedBall (0 : Plane) (Real.sqrt (1 / 3))) :=
      (convex_closedBall (0 : Plane) (Real.sqrt (1 / 3))).isConnected
        ⟨0, Metric.mem_closedBall_self (Real.sqrt_nonneg _)⟩
    have hc2 : IsConnected (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      (convex_Icc (0 : ℝ) (2 * Real.pi)).isConnected ⟨0, le_rfl, by linarith [Real.pi_pos]⟩
    exact (hc1.prod hc2).image paramU paramU_continuousOn
  refine ⟨hcomp, hconn, fun q hq => hq.1, ?_, ?_⟩
  · rw [torusU_eq]; rintro q ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5.le⟩
  · intro p hp
    let U : Set E6 := {q | q (2, 0) < 0}
    let g : E6 → Fin 3 → ℝ := fun q => ![normSq6 q - 1, q (2, 1), radSq q 1 - 1 / 3]
    let h : E6 → ℝ := fun q => 1 / 3 - radSq q 0
    have hU_open : IsOpen U := isOpen_lt (proj6 (2, 0)).continuous continuous_const
    have hpU : p ∈ U := hp.2.2.1
    have hg_smooth : ContDiff ℝ smoothOrd g := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact (ContDiff.sum fun ij _ => ((proj6 ij).contDiff.pow 2)).sub contDiff_const
      · exact (proj6 (2, 1)).contDiff
      · exact (((proj6 (1, 0)).contDiff.pow 2).add
          ((proj6 (1, 1)).contDiff.pow 2)).sub contDiff_const
    have hh_smooth : ContDiff ℝ smoothOrd h :=
      contDiff_const.sub (((proj6 (0, 0)).contDiff.pow 2).add
        ((proj6 (0, 1)).contDiff.pow 2))
    refine ⟨U, g, h, hU_open, hpU, hg_smooth.contDiffOn, hh_smooth.contDiffOn, ?_, ?_, ?_, ?_⟩
    · ext q
      simp only [Set.mem_inter_iff, volU, U, g, h, Set.mem_setOf_eq, mem_S5_iff]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4, h5⟩, _⟩
        refine ⟨h3, ?_, by linarith⟩
        ext i; fin_cases i <;> simp [h1, h2, h4]
      · rintro ⟨h3, hg0, hh0⟩
        have h1 : normSq6 q = 1 := by have := congrFun hg0 0; dsimp at this; linarith
        have h2 : q (2, 1) = 0 := by have := congrFun hg0 1; simpa using this
        have h4 : radSq q 1 = 1 / 3 := by have := congrFun hg0 2; dsimp at this; linarith
        exact ⟨⟨h1, h2, h3, h4, by linarith⟩, h3⟩
    · ext q
      rw [torusU_eq]
      simp only [Set.mem_inter_iff, U, g, h, Set.mem_setOf_eq, mem_S5_iff]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4, h5⟩, _⟩
        refine ⟨h3, ?_, by linarith⟩
        ext i; fin_cases i <;> simp [h1, h2, h4]
      · rintro ⟨h3, hg0, hh0⟩
        have h1 : normSq6 q = 1 := by have := congrFun hg0 0; dsimp at this; linarith
        have h2 : q (2, 1) = 0 := by have := congrFun hg0 1; simpa using this
        have h4 : radSq q 1 = 1 / 3 := by have := congrFun hg0 2; dsimp at this; linarith
        exact ⟨⟨h1, h2, h3, h4, by linarith⟩, h3⟩
    · -- Surjectivity of fderiv ℝ g q on volU
      rintro q ⟨⟨_, hq21, hq20, hq1, _⟩, _⟩
      have hg_fderiv : ∀ v : E6, fderiv ℝ g q v =
          ![∑ ij : Fin 3 × Fin 2, 2 * q ij * v ij,
            v (2, 1),
            2 * q (1, 0) * v (1, 0) + 2 * q (1, 1) * v (1, 1)] := by
        have hgf : HasFDerivAt g (ContinuousLinearMap.pi fun i : Fin 3 =>
            match i with
            | 0 => ∑ ij : Fin 3 × Fin 2, (2 * q ij) • proj6 ij
            | 1 => proj6 (2, 1)
            | 2 => (2 * q (1, 0)) • proj6 (1, 0) + (2 * q (1, 1)) • proj6 (1, 1)) q := by
          rw [hasFDerivAt_pi]; intro i; fin_cases i
          · exact (hasFDerivAt_normSq6 q).sub_const 1
          · exact hasFDerivAt_proj6 (2, 1) q
          · exact (hasFDerivAt_radSq 1 q).sub_const (1 / 3)
        intro v; rw [hgf.fderiv]; ext i; fin_cases i
        · simp [ContinuousLinearMap.sum_apply, proj6, smul_eq_mul, mul_assoc]
        · simp [proj6]
        · simp [proj6, smul_eq_mul, mul_assoc]
      intro y
      let c1 : ℝ := (3 / 2) * y 2
      let c20 : ℝ := (y 0 - y 2) / (2 * q (2, 0))
      let v : E6 :=
        (c1 * q (1, 0)) • EuclideanSpace.single (1, 0) 1 +
        (c1 * q (1, 1)) • EuclideanSpace.single (1, 1) 1 +
        c20 • EuclideanSpace.single (2, 0) 1 +
        (y 1) • EuclideanSpace.single (2, 1) 1
      refine ⟨v, ?_⟩
      rw [hg_fderiv v]
      have hsum : ∑ ij : Fin 3 × Fin 2, 2 * q ij * v ij = y 0 := by
        have hv : ∀ ij : Fin 3 × Fin 2, v ij =
            (if ij = (1, 0) then c1 * q (1, 0) else 0) +
            (if ij = (1, 1) then c1 * q (1, 1) else 0) +
            (if ij = (2, 0) then c20 else 0) +
            (if ij = (2, 1) then y 1 else 0) := fun ij => by
          simp [v, EuclideanSpace.single_apply, mul_ite]
        simp only [hv, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hq21]
        have hq20_ne : 2 * q (2, 0) ≠ 0 := by linarith
        have h1sq : q (1, 0) ^ 2 + q (1, 1) ^ 2 = 1 / 3 := hq1
        have hpart1 : 2 * q (1, 0) * (c1 * q (1, 0)) + 2 * q (1, 1) * (c1 * q (1, 1)) = y 2 := by
          have : 2 * q (1, 0) * (c1 * q (1, 0)) + 2 * q (1, 1) * (c1 * q (1, 1)) =
              2 * c1 * (q (1, 0) ^ 2 + q (1, 1) ^ 2) := by ring
          rw [this, h1sq]; dsimp only [c1]; ring
        have hpart2 : 2 * q (2, 0) * c20 = y 0 - y 2 := by
          dsimp only [c20]; exact mul_div_cancel₀ _ hq20_ne
        linarith
      ext i; fin_cases i
      · simpa using hsum
      · simp [v, EuclideanSpace.single_apply]
      · change 2 * q (1, 0) * v (1, 0) + 2 * q (1, 1) * v (1, 1) = y 2
        simp only [v, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul,
          mul_zero, mul_one, add_zero, zero_add, Prod.mk.injEq, Fin.reduceEq, and_self,
          and_false, false_and, ↓reduceIte]
        have h1sq : q (1, 0) ^ 2 + q (1, 1) ^ 2 = 1 / 3 := hq1
        have : 2 * q (1, 0) * (c1 * q (1, 0)) + 2 * q (1, 1) * (c1 * q (1, 1)) =
            2 * c1 * (q (1, 0) ^ 2 + q (1, 1) ^ 2) := by ring
        rw [this, h1sq]; dsimp only [c1]; ring
    · -- Surjectivity of (fderiv g q, fderiv h q) on torusU
      rintro q ⟨hqB, _⟩
      rw [torusU_eq] at hqB
      rcases hqB with ⟨_, hq21, hq20, hq1, hq0⟩
      have hg_fderiv : ∀ v : E6, fderiv ℝ g q v =
          ![∑ ij : Fin 3 × Fin 2, 2 * q ij * v ij,
            v (2, 1),
            2 * q (1, 0) * v (1, 0) + 2 * q (1, 1) * v (1, 1)] := by
        have hgf : HasFDerivAt g (ContinuousLinearMap.pi fun i : Fin 3 =>
            match i with
            | 0 => ∑ ij : Fin 3 × Fin 2, (2 * q ij) • proj6 ij
            | 1 => proj6 (2, 1)
            | 2 => (2 * q (1, 0)) • proj6 (1, 0) + (2 * q (1, 1)) • proj6 (1, 1)) q := by
          rw [hasFDerivAt_pi]; intro i; fin_cases i
          · exact (hasFDerivAt_normSq6 q).sub_const 1
          · exact hasFDerivAt_proj6 (2, 1) q
          · exact (hasFDerivAt_radSq 1 q).sub_const (1 / 3)
        intro v; rw [hgf.fderiv]; ext i; fin_cases i
        · simp [ContinuousLinearMap.sum_apply, proj6, smul_eq_mul, mul_assoc]
        · simp [proj6]
        · simp [proj6, smul_eq_mul, mul_assoc]
      have hh_fderiv : ∀ v : E6, fderiv ℝ h q v =
          -(2 * q (0, 0) * v (0, 0) + 2 * q (0, 1) * v (0, 1)) := by
        have hhf : HasFDerivAt h (0 - ((2 * q (0, 0)) • proj6 (0, 0) + (2 * q (0, 1)) • proj6 (0, 1))) q := by
          have hsub := (hasFDerivAt_const (1 / 3 : ℝ) q).sub (hasFDerivAt_radSq 0 q)
          have hfun : h = (fun _ : E6 => (1 / 3 : ℝ)) - (fun x : E6 => radSq x 0) := rfl
          rwa [← hfun] at hsub
        intro v; rw [hhf.fderiv]; simp [proj6, smul_eq_mul]
      rintro ⟨y, z⟩
      let c0 : ℝ := -(3 / 2) * z
      let c1 : ℝ := (3 / 2) * y 2
      let c20 : ℝ := (y 0 + z - y 2) / (2 * q (2, 0))
      let v : E6 :=
        (c0 * q (0, 0)) • EuclideanSpace.single (0, 0) 1 +
        (c0 * q (0, 1)) • EuclideanSpace.single (0, 1) 1 +
        (c1 * q (1, 0)) • EuclideanSpace.single (1, 0) 1 +
        (c1 * q (1, 1)) • EuclideanSpace.single (1, 1) 1 +
        c20 • EuclideanSpace.single (2, 0) 1 +
        (y 1) • EuclideanSpace.single (2, 1) 1
      refine ⟨v, ?_⟩
      apply Prod.ext
      · dsimp only
        rw [hg_fderiv v]
        have hsum : ∑ ij : Fin 3 × Fin 2, 2 * q ij * v ij = y 0 := by
          have hv : ∀ ij : Fin 3 × Fin 2, v ij =
              (if ij = (0, 0) then c0 * q (0, 0) else 0) +
              (if ij = (0, 1) then c0 * q (0, 1) else 0) +
              (if ij = (1, 0) then c1 * q (1, 0) else 0) +
              (if ij = (1, 1) then c1 * q (1, 1) else 0) +
              (if ij = (2, 0) then c20 else 0) +
              (if ij = (2, 1) then y 1 else 0) := fun ij => by
            simp [v, EuclideanSpace.single_apply, mul_ite]
          simp only [hv, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hq21]
          have hq20_ne : 2 * q (2, 0) ≠ 0 := by linarith
          have h0sq : q (0, 0) ^ 2 + q (0, 1) ^ 2 = 1 / 3 := hq0
          have h1sq : q (1, 0) ^ 2 + q (1, 1) ^ 2 = 1 / 3 := hq1
          have hpart0 : 2 * q (0, 0) * (c0 * q (0, 0)) + 2 * q (0, 1) * (c0 * q (0, 1)) = -z := by
            have : 2 * q (0, 0) * (c0 * q (0, 0)) + 2 * q (0, 1) * (c0 * q (0, 1)) =
                2 * c0 * (q (0, 0) ^ 2 + q (0, 1) ^ 2) := by ring
            rw [this, h0sq]; dsimp only [c0]; ring
          have hpart1 : 2 * q (1, 0) * (c1 * q (1, 0)) + 2 * q (1, 1) * (c1 * q (1, 1)) = y 2 := by
            have : 2 * q (1, 0) * (c1 * q (1, 0)) + 2 * q (1, 1) * (c1 * q (1, 1)) =
                2 * c1 * (q (1, 0) ^ 2 + q (1, 1) ^ 2) := by ring
            rw [this, h1sq]; dsimp only [c1]; ring
          have hpart2 : 2 * q (2, 0) * c20 = y 0 + z - y 2 := by
            dsimp only [c20]; exact mul_div_cancel₀ _ hq20_ne
          linarith
        ext i; fin_cases i
        · simpa using hsum
        · simp [v, EuclideanSpace.single_apply]
        · change 2 * q (1, 0) * v (1, 0) + 2 * q (1, 1) * v (1, 1) = y 2
          simp only [v, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul,
            mul_zero, mul_one, add_zero, zero_add, Prod.mk.injEq, Fin.reduceEq, and_self,
            and_false, false_and, ↓reduceIte]
          have h1sq : q (1, 0) ^ 2 + q (1, 1) ^ 2 = 1 / 3 := hq1
          have : 2 * q (1, 0) * (c1 * q (1, 0)) + 2 * q (1, 1) * (c1 * q (1, 1)) =
              2 * c1 * (q (1, 0) ^ 2 + q (1, 1) ^ 2) := by ring
          rw [this, h1sq]; dsimp only [c1]; ring
      · dsimp only
        rw [hh_fderiv v]
        simp only [v, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul,
          mul_zero, mul_one, add_zero, zero_add, Prod.mk.injEq, Fin.reduceEq, and_self,
          and_false, false_and, ↓reduceIte]
        have h0sq : q (0, 0) ^ 2 + q (0, 1) ^ 2 = 1 / 3 := hq0
        have : -(2 * q (0, 0) * (c0 * q (0, 0)) + 2 * q (0, 1) * (c0 * q (0, 1))) =
            -(2 * c0 * (q (0, 0) ^ 2 + q (0, 1) ^ 2)) := by ring
        rw [this, h0sq]; dsimp only [c0]; ring

/-- Linear projection `E6 → ℝ³` that is injective on `tangent volU p`. -/
def piU (p : E6) : E6 →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v (0, 0), v (0, 1), -p (1, 1) * v (1, 0) + p (1, 0) * v (1, 1)]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring

/-- Orientation 3-form on `volU`: pullback of `det` along `piU p`. -/
def etaU (p : E6) : E6 [⋀^Fin 3]→ₗ[ℝ] ℝ :=
  (Matrix.detRowAlternating (R := ℝ) (n := Fin 3)).compLinearMap (piU p)

private lemma isSeifert3_volU : IsSeifert3 volU (torusU phi Real.pi) etaU := by
  refine ⟨isVolume_volU, ?_, ?_⟩
  · intro t
    have hcont : Continuous (fun p : E6 => etaU p t) := by
      have heq : (fun p : E6 => etaU p t) = fun p => Matrix.det (Matrix.of fun i => piU p (t i)) := by
        funext p; rfl
      rw [heq]
      simp only [Matrix.det_apply]
      refine continuous_finset_sum _ fun σ _ => (continuous_finset_prod _ fun j _ => ?_).const_smul _
      change Continuous fun p : E6 => piU p (t (σ j)) j
      fin_cases j
      · exact continuous_const
      · exact continuous_const
      · exact (((proj6 (1, 1)).continuous.neg.mul continuous_const).add
          ((proj6 (1, 0)).continuous.mul continuous_const))
    exact hcont.continuousOn
  · intro p hp t hli ht
    -- Show piU p is injective on tangent volU p
    have hinj : ∀ v ∈ tangent volU p, piU p v = 0 → v = 0 := by
      intro v hv hpi
      have hv00 : v (0, 0) = 0 := by simpa [piU] using congrFun hpi 0
      have hv01 : v (0, 1) = 0 := by simpa [piU] using congrFun hpi 1
      have hrot : -p (1, 1) * v (1, 0) + p (1, 0) * v (1, 1) = 0 := by
        simpa [piU] using congrFun hpi 2
      have hv21 : v (2, 1) = 0 :=
        fderiv_eq_zero_on_tangent hp (fun q hq => hq.2.1) (hasFDerivAt_proj6 (2, 1) p) v hv
      have hrad1 : 2 * p (1, 0) * v (1, 0) + 2 * p (1, 1) * v (1, 1) = 0 := by
        have h := fderiv_eq_zero_on_tangent hp (fun q hq => hq.2.2.2.1) (hasFDerivAt_radSq 1 p) v hv
        simpa [proj6, smul_eq_mul, mul_assoc] using h
      have h1sq : p (1, 0) ^ 2 + p (1, 1) ^ 2 = 1 / 3 := hp.2.2.2.1
      have hv10 : v (1, 0) = 0 := by
        have hm : (p (1, 0) ^ 2 + p (1, 1) ^ 2) * v (1, 0) = 0 := by
          linear_combination (p (1, 0) / 2) * hrad1 - p (1, 1) * hrot
        rw [h1sq] at hm; linarith
      have hv11 : v (1, 1) = 0 := by
        have hm : (p (1, 0) ^ 2 + p (1, 1) ^ 2) * v (1, 1) = 0 := by
          linear_combination (p (1, 1) / 2) * hrad1 + p (1, 0) * hrot
        rw [h1sq] at hm; linarith
      have hnorm : ∑ ij : Fin 3 × Fin 2, 2 * p ij * v ij = 0 := by
        have h := fderiv_eq_zero_on_tangent hp (fun q hq => (mem_S5_iff q).mp hq.1) (hasFDerivAt_normSq6 p) v hv
        simpa [ContinuousLinearMap.sum_apply, proj6, smul_eq_mul, mul_assoc] using h
      rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two] at hnorm
      simp only [hv00, hv01, hv10, hv11, hv21, mul_zero, add_zero, zero_add] at hnorm
      have hp20_ne : 2 * p (2, 0) ≠ 0 := by linarith [hp.2.2.1]
      have hv20 : v (2, 0) = 0 := (mul_eq_zero.mp hnorm).resolve_left hp20_ne
      ext ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> assumption
    -- Therefore piU p ∘ t is linearly independent in Fin 3 → ℝ
    have hli_pi : LinearIndependent ℝ (fun j : Fin 3 => piU p (t j)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hcomb_mem : (∑ j : Fin 3, g j • t j) ∈ tangent volU p :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (ht j)
      have hpi0 : piU p (∑ j : Fin 3, g j • t j) = 0 := by
        rw [map_sum]; simp only [map_smul]; exact hg
      have h0 : ∑ j : Fin 3, g j • t j = 0 := hinj _ hcomb_mem hpi0
      exact Fintype.linearIndependent_iff.mp hli g h0
    -- A 3×3 matrix with linearly independent rows has nonzero determinant
    intro hdet0
    have hM_det : (Matrix.of fun j : Fin 3 => piU p (t j)).det = 0 := hdet0
    have hnot_ind : ¬ LinearIndependent ℝ (Matrix.of fun j : Fin 3 => piU p (t j)) := by
      intro hind
      have hunit : IsUnit (Matrix.of fun j : Fin 3 => piU p (t j)).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp
          ((Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of fun j : Fin 3 => piU p (t j))).mp hind)
      rw [hM_det] at hunit
      exact not_isUnit_zero hunit
    exact hnot_ind hli_pi

end Mo323576

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323576.main) := by
  intro hmain
  have hdisj : (⋂ a : Fin 3, Mo323576.volW a) ∩ Mo323576.volU = ∅ := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_and]
    intro hW hU
    have hpos : 0 < q (2, 0) := (hW 2).2.2.1
    have hneg : q (2, 0) < 0 := hU.2.2.1
    linarith
  have hgp : InGeneralPosition Mo323576.volW (fun a => torusW Mo323576.phi (Mo323576.rho a) a 0)
      Mo323576.normalW Mo323576.volU (torusU Mo323576.phi Real.pi) := by
    intro p hp
    rw [hdisj] at hp
    exact hp.elim
  have hres := hmain 2 Mo323576.phi Mo323576.isThickenedTorus_phi Mo323576.rho Mo323576.rho_inj
    Mo323576.rho_mem (fun _ => 0) Real.pi Mo323576.volW Mo323576.normalW
    Mo323576.volU Mo323576.etaU Mo323576.isSeifert4_volW Mo323576.isSeifert3_volU hgp
  have hcount : quarticCount Mo323576.volW Mo323576.normalW Mo323576.volU Mo323576.etaU = 0 := by
    simp [quarticCount, hdisj]
  rw [hcount] at hres
  norm_num at hres
