import OMAReductions.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H2_R1
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
Exact C-infinity polynomial Dirichlet solver on B(0, R) in R^9 for (-Delta + 2) u = P, u|_{sphere} = Q.
-/

open EuclideanGeometry InnerProductSpace Set Filter Metric Finset
open scoped Laplacian Topology BigOperators ContDiff

namespace DeGiorgiH1

section PDeriv

private lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

private lemma one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

private noncomputable def coordCLM (j : Fin 9) : ℝ^9 →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) j

private noncomputable def eBasis (i : Fin 9) : ℝ^9 :=
  EuclideanSpace.basisFun (Fin 9) ℝ i

private lemma eBasis_apply (i j : Fin 9) : eBasis i j = if j = i then 1 else 0 := by
  simp [eBasis, EuclideanSpace.single]

private lemma eBasis_norm (i : Fin 9) : ‖eBasis i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 9) ℝ).orthonormal.1 i

private noncomputable def pderivE (i : Fin 9) (u : ℝ^9 → ℝ) (x : ℝ^9) : ℝ :=
  fderiv ℝ u x (eBasis i)

private lemma hasDerivAt_line_of_hasFDerivAt {u : ℝ^9 → ℝ} {L : ℝ^9 →L[ℝ] ℝ} {x : ℝ^9}
    (h : HasFDerivAt u L x) (v : ℝ^9) :
    HasDerivAt (fun t : ℝ => u (x + t • v)) (L v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have h' : HasFDerivAt u L (x + (0 : ℝ) • v) := by simpa using h
  exact h'.comp_hasDerivAt (0 : ℝ) hl

private lemma pderivE_eq_deriv {u : ℝ^9 → ℝ} {x : ℝ^9} (hu : DifferentiableAt ℝ u x) (i : Fin 9) :
    pderivE i u x = deriv (fun t : ℝ => u (x + t • eBasis i)) 0 :=
  ((hasDerivAt_line_of_hasFDerivAt hu.hasFDerivAt (eBasis i)).deriv).symm

private lemma contDiff_pderivE {u : ℝ^9 → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 9) :
    ContDiff ℝ ∞ (pderivE i u) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiffAt_pderivE {u : ℝ^9 → ℝ} {x : ℝ^9} {n : ℕ}
    (hu : ContDiffAt ℝ (n + 1 : ℕ) u x) (i : Fin 9) :
    ContDiffAt ℝ n (pderivE i u) x :=
  (hu.fderiv_right (by norm_cast)).clm_apply contDiffAt_const

private lemma pderivE_const (c : ℝ) (i : Fin 9) (x : ℝ^9) :
    pderivE i (fun _ => c) x = 0 := by
  simp [pderivE]

private lemma pderivE_add {u v : ℝ^9 → ℝ} {x : ℝ^9} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (i : Fin 9) :
    pderivE i (fun y => u y + v y) x = pderivE i u x + pderivE i v x := by
  simp only [pderivE]
  change fderiv ℝ (u + v) x (eBasis i) = _
  rw [fderiv_add hu hv]
  rfl

private lemma pderivE_sub {u v : ℝ^9 → ℝ} {x : ℝ^9} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (i : Fin 9) :
    pderivE i (fun y => u y - v y) x = pderivE i u x - pderivE i v x := by
  simp only [pderivE]
  change fderiv ℝ (u - v) x (eBasis i) = _
  rw [fderiv_sub hu hv]
  rfl

private lemma pderivE_smul (c : ℝ) {u : ℝ^9 → ℝ} {x : ℝ^9} (hu : DifferentiableAt ℝ u x)
    (i : Fin 9) :
    pderivE i (fun y => c * u y) x = c * pderivE i u x := by
  simp only [pderivE]
  have h : (fun y => c * u y) = c • u := rfl
  rw [h, fderiv_const_smul hu]
  rfl

private lemma pderivE_mul {u v : ℝ^9 → ℝ} {x : ℝ^9} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (i : Fin 9) :
    pderivE i (fun y => u y * v y) x = pderivE i u x * v x + u x * pderivE i v x := by
  simp only [pderivE]
  have h : fderiv ℝ (fun y => u y * v y) x = u x • fderiv ℝ v x + v x • fderiv ℝ u x :=
    (hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma pderivE_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ^9 → ℝ) {x : ℝ^9}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (i : Fin 9) :
    pderivE i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, pderivE i (f a) x := by
  simp only [pderivE]
  have h := (HasFDerivAt.fun_sum (u := s) (fun a ha => (hf a ha).hasFDerivAt)).fderiv
  rw [h, _root_.sum_apply]

private lemma pderivE_coord (j i : Fin 9) (x : ℝ^9) :
    pderivE i (fun y : ℝ^9 => y j) x = if j = i then 1 else 0 := by
  have h : HasFDerivAt (fun y : ℝ^9 => y j) (coordCLM j) x := (coordCLM j).hasFDerivAt
  rw [pderivE, h.fderiv]
  change (eBasis i) j = if j = i then 1 else 0
  exact eBasis_apply i j

private lemma pderivE_comm {u : ℝ^9 → ℝ} {x : ℝ^9} (hu : ContDiffAt ℝ 2 u x) (i j : Fin 9) :
    pderivE i (pderivE j u) x = pderivE j (pderivE i u) x := by
  have hsym := hu.isSymmSndFDerivAt (by simp)
  have h1 : pderivE i (pderivE j u) x = fderiv ℝ (fderiv ℝ u) x (eBasis i) (eBasis j) := by
    have hfd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
      ((hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hclm := hfd.clm_apply (hasFDerivAt_const (eBasis j) x)
    have heq : (fun y => fderiv ℝ u y (eBasis j)) = pderivE j u := rfl
    rw [heq] at hclm
    simp [pderivE, hclm.fderiv]
  have h2 : pderivE j (pderivE i u) x = fderiv ℝ (fderiv ℝ u) x (eBasis j) (eBasis i) := by
    have hfd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
      ((hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hclm := hfd.clm_apply (hasFDerivAt_const (eBasis i) x)
    have heq : (fun y => fderiv ℝ u y (eBasis i)) = pderivE i u := rfl
    rw [heq] at hclm
    simp [pderivE, hclm.fderiv]
  rw [h1, h2]
  exact hsym.eq (eBasis i) (eBasis j)

private lemma laplacian_eq_sum_pderivE {u : ℝ^9 → ℝ} {x : ℝ^9} (hu : ContDiffAt ℝ 2 u x) :
    (Δ u) x = ∑ i : Fin 9, pderivE i (pderivE i u) x := by
  let b := EuclideanSpace.basisFun (Fin 9) ℝ
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u b) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hfd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    ((hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hclm := hfd.clm_apply (hasFDerivAt_const (eBasis i) x)
  have heq : (fun y => fderiv ℝ u y (eBasis i)) = pderivE i u := rfl
  rw [heq] at hclm
  simpa [pderivE, eBasis, b] using (congrArg (fun L : ℝ^9 →L[ℝ] ℝ => L (eBasis i)) hclm.fderiv).symm

private lemma laplacian_pderivE {u : ℝ^9 → ℝ} (hu : ContDiff ℝ ∞ u) (k : Fin 9) (x : ℝ^9) :
    (Δ (pderivE k u)) x = pderivE k (Δ u) x := by
  have hpk : ContDiff ℝ ∞ (pderivE k u) := contDiff_pderivE hu k
  rw [laplacian_eq_sum_pderivE (hpk.contDiffAt.of_le two_le_infty)]
  have hΔ_eq : (Δ u) = fun y => ∑ i : Fin 9, pderivE i (pderivE i u) y := by
    funext y
    exact laplacian_eq_sum_pderivE (hu.contDiffAt.of_le two_le_infty)
  rw [hΔ_eq, pderivE_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : pderivE i (pderivE k u) = pderivE k (pderivE i u) := by
      funext y
      exact pderivE_comm (hu.contDiffAt.of_le two_le_infty) i k
    rw [h1]
    exact pderivE_comm ((contDiff_pderivE hu i).contDiffAt.of_le two_le_infty) i k
  · intro i _
    exact ((contDiff_pderivE (contDiff_pderivE hu i) i).differentiable (by simp)).differentiableAt

private lemma laplacian_const (c : ℝ) (x : ℝ^9) : (Δ (fun _ : ℝ^9 => c)) x = 0 := by
  rw [laplacian_eq_sum_pderivE contDiffAt_const]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : pderivE i (fun _ : ℝ^9 => c) = fun _ => 0 := by
    funext y; exact pderivE_const c i y
  rw [h0, pderivE_const]

private lemma laplacian_add_fn {u v : ℝ^9 → ℝ} {x : ℝ^9} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) :
    (Δ (fun y => u y + v y)) x = (Δ u) x + (Δ v) x :=
  hu.laplacian_add hv

private lemma laplacian_sum_fn {ι : Type*} (s : Finset ι) (f : ι → ℝ^9 → ℝ) {x : ℝ^9}
    (hf : ∀ a ∈ s, ContDiffAt ℝ 2 (f a) x) :
    (Δ (fun y => ∑ a ∈ s, f a y)) x = ∑ a ∈ s, (Δ (f a)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [laplacian_const]
  | insert a s ha ih =>
    have hfa : ContDiffAt ℝ 2 (f a) x := hf a (mem_insert_self a s)
    have hfs : ContDiffAt ℝ 2 (fun y => ∑ b ∈ s, f b y) x :=
      ContDiffAt.sum fun b hb => hf b (mem_insert_of_mem hb)
    have heq : (fun y => ∑ b ∈ insert a s, f b y) = fun y => f a y + ∑ b ∈ s, f b y := by
      funext y; exact Finset.sum_insert ha
    rw [heq, laplacian_add_fn hfa hfs, Finset.sum_insert ha, ih (fun b hb => hf b (mem_insert_of_mem hb))]

private lemma norm_sq_eq_sum (x : ℝ^9) : ‖x‖ ^ 2 = ∑ i : Fin 9, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma contDiff_norm_sq : ContDiff ℝ ∞ (fun x : ℝ^9 => ‖x‖ ^ 2) := by
  have heq : (fun x : ℝ^9 => ‖x‖ ^ 2) = fun x => ∑ i : Fin 9, (coordCLM i x) ^ 2 := by
    funext x; simp [norm_sq_eq_sum, coordCLM]
  rw [heq]
  exact ContDiff.sum fun i _ => (((coordCLM i).contDiff).of_le le_top).pow 2

private lemma pderivE_norm_sq (i : Fin 9) (x : ℝ^9) :
    pderivE i (fun y : ℝ^9 => ‖y‖ ^ 2) x = 2 * x i := by
  have heq : (fun y : ℝ^9 => ‖y‖ ^ 2) = fun y => ∑ j : Fin 9, (y j) * (y j) := by
    funext y; rw [norm_sq_eq_sum]; refine Finset.sum_congr rfl fun j _ => sq (y j)
  rw [heq, pderivE_sum]
  · have hterm : ∀ j : Fin 9, pderivE i (fun y : ℝ^9 => y j * y j) x = if j = i then 2 * x i else 0 := by
      intro j
      have hd : DifferentiableAt ℝ (fun y : ℝ^9 => y j) x := (coordCLM j).differentiableAt
      rw [pderivE_mul hd hd, pderivE_coord]
      split_ifs with h
      · subst h; ring
      · ring
    simp [hterm]
  · intro j _
    have hd : DifferentiableAt ℝ (fun y : ℝ^9 => y j) x := (coordCLM j).differentiableAt
    exact hd.mul hd

private lemma pderivE_comp_norm_sq {φ : ℝ → ℝ} {x : ℝ^9} (hφ : DifferentiableAt ℝ φ (‖x‖ ^ 2))
    (i : Fin 9) :
    pderivE i (fun y : ℝ^9 => φ (‖y‖ ^ 2)) x = 2 * x i * deriv φ (‖x‖ ^ 2) := by
  have hns : DifferentiableAt ℝ (fun y : ℝ^9 => ‖y‖ ^ 2) x :=
    (contDiff_norm_sq.differentiable (by simp)).differentiableAt
  have hcomp : HasFDerivAt (fun y : ℝ^9 => φ (‖y‖ ^ 2))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ (‖x‖ ^ 2))).comp
        (fderiv ℝ (fun y : ℝ^9 => ‖y‖ ^ 2) x)) x :=
    hφ.hasDerivAt.hasFDerivAt.comp x hns.hasFDerivAt
  have hval : pderivE i (fun y : ℝ^9 => φ (‖y‖ ^ 2)) x =
      deriv φ (‖x‖ ^ 2) * pderivE i (fun y : ℝ^9 => ‖y‖ ^ 2) x := by
    simp only [pderivE, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
    ring
  rw [hval, pderivE_norm_sq]
  ring

private lemma laplacian_radial_mul_harmonic {φ : ℝ → ℝ} {h : ℝ^9 → ℝ} {k : ℕ}
    (hφ : ContDiff ℝ 2 φ) (hh : ContDiff ℝ 2 h)
    (heuler : ∀ x : ℝ^9, ∑ i : Fin 9, x i * pderivE i h x = (k : ℝ) * h x)
    (hharm : ∀ x : ℝ^9, (Δ h) x = 0) (x : ℝ^9) :
    (Δ (fun y => φ (‖y‖ ^ 2) * h y)) x =
      (4 * ‖x‖ ^ 2 * deriv (deriv φ) (‖x‖ ^ 2) + (18 + 4 * (k : ℝ)) * deriv φ (‖x‖ ^ 2)) * h x := by
  have hφc : ContDiff ℝ 2 (fun y : ℝ^9 => φ (‖y‖ ^ 2)) :=
    hφ.comp (contDiff_norm_sq.of_le two_le_infty)
  have hprod : ContDiff ℝ 2 (fun y : ℝ^9 => φ (‖y‖ ^ 2) * h y) := hφc.mul hh
  rw [laplacian_eq_sum_pderivE hprod.contDiffAt]
  have hfirst : ∀ i : Fin 9, pderivE i (fun y => φ (‖y‖ ^ 2) * h y) =
      fun y => 2 * y i * deriv φ (‖y‖ ^ 2) * h y + φ (‖y‖ ^ 2) * pderivE i h y := by
    intro i; funext y
    rw [pderivE_mul (hφc.differentiable (by norm_num)).differentiableAt
      (hh.differentiable (by norm_num)).differentiableAt,
      pderivE_comp_norm_sq (hφ.differentiable (by norm_num)).differentiableAt]
  have hφ' : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (hφ.of_le (by norm_num : ((1 : ℕ) + 1 : WithTop ℕ∞) ≤ 2))).2.2
  have hφ'c : ContDiff ℝ 1 (fun y : ℝ^9 => deriv φ (‖y‖ ^ 2)) :=
    hφ'.comp (contDiff_norm_sq.of_le one_le_infty)
  have hsec : ∀ i : Fin 9, pderivE i (pderivE i (fun y => φ (‖y‖ ^ 2) * h y)) x =
      2 * deriv φ (‖x‖ ^ 2) * h x + 4 * (x i) ^ 2 * deriv (deriv φ) (‖x‖ ^ 2) * h x +
      4 * x i * deriv φ (‖x‖ ^ 2) * pderivE i h x + φ (‖x‖ ^ 2) * pderivE i (pderivE i h) x := by
    intro i
    rw [hfirst i]
    have hcoord : DifferentiableAt ℝ (fun y : ℝ^9 => y i) x := (coordCLM i).differentiableAt
    have hdi : DifferentiableAt ℝ (fun y : ℝ^9 => 2 * y i) x := (differentiableAt_const 2).mul hcoord
    have hdφ' : DifferentiableAt ℝ (fun y : ℝ^9 => deriv φ (‖y‖ ^ 2)) x :=
      (hφ'c.differentiable one_ne_zero).differentiableAt
    have hdh : DifferentiableAt ℝ h x := (hh.differentiable (by norm_num)).differentiableAt
    have hdφ : DifferentiableAt ℝ (fun y : ℝ^9 => φ (‖y‖ ^ 2)) x :=
      (hφc.differentiable (by norm_num)).differentiableAt
    have hdp : DifferentiableAt ℝ (pderivE i h) x :=
      ((contDiffAt_pderivE (n := 1) hh.contDiffAt i).differentiableAt one_ne_zero)
    have hmul1 : DifferentiableAt ℝ (fun y : ℝ^9 => 2 * y i * deriv φ (‖y‖ ^ 2)) x := hdi.mul hdφ'
    have hmul2 : DifferentiableAt ℝ (fun y : ℝ^9 => 2 * y i * deriv φ (‖y‖ ^ 2) * h y) x := hmul1.mul hdh
    have hmul3 : DifferentiableAt ℝ (fun y : ℝ^9 => φ (‖y‖ ^ 2) * pderivE i h y) x := hdφ.mul hdp
    rw [pderivE_add hmul2 hmul3, pderivE_mul hmul1 hdh, pderivE_mul hdi hdφ', pderivE_mul hdφ hdp]
    rw [pderivE_smul 2 hcoord]
    rw [pderivE_coord, if_pos rfl]
    rw [pderivE_comp_norm_sq (hφ'.differentiable one_ne_zero).differentiableAt]
    rw [pderivE_comp_norm_sq (hφ.differentiable (by norm_num)).differentiableAt]
    ring
  simp_rw [hsec]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have s1 : ∑ _i : Fin 9, 2 * deriv φ (‖x‖ ^ 2) * h x = 18 * deriv φ (‖x‖ ^ 2) * h x := by
    simp; ring
  have s2 : ∑ i : Fin 9, 4 * (x i) ^ 2 * deriv (deriv φ) (‖x‖ ^ 2) * h x =
      4 * ‖x‖ ^ 2 * deriv (deriv φ) (‖x‖ ^ 2) * h x := by
    have : ∑ i : Fin 9, 4 * (x i) ^ 2 * deriv (deriv φ) (‖x‖ ^ 2) * h x =
        (∑ i : Fin 9, (x i) ^ 2) * (4 * deriv (deriv φ) (‖x‖ ^ 2) * h x) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, ← norm_sq_eq_sum]; ring
  have s3 : ∑ i : Fin 9, 4 * x i * deriv φ (‖x‖ ^ 2) * pderivE i h x =
      4 * (k : ℝ) * deriv φ (‖x‖ ^ 2) * h x := by
    have : ∑ i : Fin 9, 4 * x i * deriv φ (‖x‖ ^ 2) * pderivE i h x =
        4 * deriv φ (‖x‖ ^ 2) * ∑ i : Fin 9, x i * pderivE i h x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, heuler x]; ring
  have s4 : ∑ i : Fin 9, φ (‖x‖ ^ 2) * pderivE i (pderivE i h) x = 0 := by
    rw [← Finset.mul_sum, ← laplacian_eq_sum_pderivE hh.contDiffAt, hharm x, mul_zero]
  rw [s1, s2, s3, s4]
  ring

end PDeriv

section PowerSeries

private noncomputable def psEval (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' m : ℕ, c m * t ^ m

private def psDeriv (c : ℕ → ℝ) (m : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) * c (m + 1)

private lemma psDeriv_bound {c : ℕ → ℝ} {C : ℝ} (hc : ∀ m : ℕ, |c m| ≤ C / (m.factorial : ℝ)) :
    ∀ m : ℕ, |psDeriv c m| ≤ C / (m.factorial : ℝ) := by
  intro m
  simp only [psDeriv, abs_mul, Nat.abs_cast]
  have h1 := hc (m + 1)
  have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  calc ((m + 1 : ℕ) : ℝ) * |c (m + 1)|
      ≤ ((m + 1 : ℕ) : ℝ) * (C / ((m + 1).factorial : ℝ)) := by gcongr
    _ = C / (m.factorial : ℝ) := by rw [hfac]; field_simp

private lemma summable_ps {c : ℕ → ℝ} {C : ℝ}
    (hc : ∀ m : ℕ, |c m| ≤ C / (m.factorial : ℝ)) (t : ℝ) :
    Summable (fun m : ℕ => c m * t ^ m) := by
  have hdom : Summable (fun m : ℕ => C * (|t| ^ m / (m.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial |t|).mul_left C
  refine Summable.of_norm_bounded hdom fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have h1 := hc m
  calc |c m| * |t| ^ m ≤ (C / (m.factorial : ℝ)) * |t| ^ m := by gcongr
    _ = C * (|t| ^ m / (m.factorial : ℝ)) := by ring

private lemma hasDerivAt_psEval {c : ℕ → ℝ} {C : ℝ}
    (hc : ∀ m : ℕ, |c m| ≤ C / (m.factorial : ℝ)) (t : ℝ) :
    HasDerivAt (psEval c) (psEval (psDeriv c) t) t := by
  let R : ℝ := |t| + 1
  have hR : 0 < R := by positivity
  have ht_mem : t ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    linarith
  let f : ℕ → ℝ → ℝ := fun m y => c m * y ^ m
  let f' : ℕ → ℝ → ℝ := fun m y => match m with
    | 0 => 0
    | k + 1 => ((k + 1 : ℕ) : ℝ) * c (k + 1) * y ^ k
  let u : ℕ → ℝ := fun m => match m with
    | 0 => 0
    | k + 1 => C * (R ^ k / (k.factorial : ℝ))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial R).mul_left C
  have hf_sum : Summable (fun m => f m t) := summable_ps hc t
  have hderiv : ∀ m : ℕ, ∀ y ∈ Metric.ball (0 : ℝ) R, HasDerivAt (f m) (f' m y) y := by
    intro m y _
    cases m with
    | zero => simpa [f, f'] using hasDerivAt_const y (c 0)
    | succ k =>
      have hp := (hasDerivAt_pow (k + 1) y).const_mul (c (k + 1))
      simpa [f, f', mul_assoc, mul_left_comm, mul_comm] using hp
  have hCnn : 0 ≤ C := by
    have h0 := hc 0
    simp only [Nat.factorial_zero, Nat.cast_one, div_one] at h0
    linarith [abs_nonneg (c 0)]
  have hbound : ∀ m : ℕ, ∀ y ∈ Metric.ball (0 : ℝ) R, ‖f' m y‖ ≤ u m := by
    intro m y hy
    cases m with
    | zero => simp [f', u]
    | succ k =>
      have hyR : |y| ≤ R := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
        exact hy.le
      simp only [f', u, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
      have h1 := psDeriv_bound hc k
      simp only [psDeriv, abs_mul, Nat.abs_cast] at h1
      calc ((k + 1 : ℕ) : ℝ) * |c (k + 1)| * |y| ^ k
          ≤ (C / (k.factorial : ℝ)) * R ^ k := by
            gcongr
        _ = C * (R ^ k / (k.factorial : ℝ)) := by ring
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hderiv hbound ht_mem hf_sum ht_mem
  have hval : (∑' m : ℕ, f' m t) = psEval (psDeriv c) t := by
    have hsum' : Summable (fun m => f' m t) :=
      Summable.of_norm_bounded hu fun m => hbound m t ht_mem
    rw [hsum'.tsum_eq_zero_add]
    simp [f', psEval, psDeriv]
  rwa [hval] at htsum

private lemma deriv_psEval {c : ℕ → ℝ} {C : ℝ}
    (hc : ∀ m : ℕ, |c m| ≤ C / (m.factorial : ℝ)) :
    deriv (psEval c) = psEval (psDeriv c) := by
  funext t
  exact (hasDerivAt_psEval hc t).deriv

private lemma contDiff_nat_psEval (n : ℕ) :
    ∀ {c : ℕ → ℝ} {C : ℝ}, (∀ m : ℕ, |c m| ≤ C / (m.factorial : ℝ)) →
      ContDiff ℝ n (psEval c) := by
  induction n with
  | zero =>
    intro c C hc
    exact contDiff_zero.mpr (Differentiable.continuous fun t => (hasDerivAt_psEval hc t).differentiableAt)
  | succ n ih =>
    intro c C hc
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_psEval hc t).differentiableAt, by simp, ?_⟩
    rw [deriv_psEval hc]
    exact ih (psDeriv_bound hc)

private lemma contDiff_top_psEval {c : ℕ → ℝ} {C : ℝ}
    (hc : ∀ m : ℕ, |c m| ≤ C / (m.factorial : ℝ)) :
    ContDiff ℝ ∞ (psEval c) :=
  contDiff_infty.mpr fun n => contDiff_nat_psEval n hc

private lemma ode_psEval {c : ℕ → ℝ} {C : ℝ}
    (hc : ∀ m : ℕ, |c m| ≤ C / (m.factorial : ℝ)) (k : ℕ) (t : ℝ) :
    -(4 * t * deriv (deriv (psEval c)) t + (18 + 4 * (k : ℝ)) * deriv (psEval c) t) +
      2 * psEval c t =
      ∑' m : ℕ, (2 * c m - 2 * ((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 2 * (k : ℝ) + 9) * c (m + 1)) * t ^ m := by
  have hc1 := psDeriv_bound hc
  have hc2 := psDeriv_bound hc1
  rw [deriv_psEval hc, deriv_psEval hc1]
  have hs0 : Summable (fun m => (2 * c m) * t ^ m) := by
    simpa [mul_assoc] using (summable_ps hc t).mul_left 2
  have hs1 : Summable (fun m => (-(18 + 4 * (k : ℝ)) * psDeriv c m) * t ^ m) := by
    simpa [mul_assoc] using (summable_ps hc1 t).mul_left (-(18 + 4 * (k : ℝ)))
  have hshift : 4 * t * psEval (psDeriv (psDeriv c)) t =
      ∑' m : ℕ, (4 * (m : ℝ) * psDeriv c m) * t ^ m := by
    have hsum_rhs : Summable (fun m : ℕ => (4 * (m : ℝ) * psDeriv c m) * t ^ m) := by
      rw [← summable_nat_add_iff 1]
      have htmp := (summable_ps hc2 t).mul_left (4 * t)
      refine htmp.congr fun m => ?_
      simp only [psDeriv, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    rw [hsum_rhs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    rw [psEval, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    simp only [psDeriv, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have hs2' : Summable (fun m : ℕ => (-(4 * (m : ℝ) * psDeriv c m)) * t ^ m) := by
    have hsum_rhs : Summable (fun m : ℕ => (4 * (m : ℝ) * psDeriv c m) * t ^ m) := by
      rw [← summable_nat_add_iff 1]
      have htmp := (summable_ps hc2 t).mul_left (4 * t)
      refine htmp.congr fun m => ?_
      simp only [psDeriv, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    simpa using hsum_rhs.neg
  have hleft : -(4 * t * psEval (psDeriv (psDeriv c)) t + (18 + 4 * (k : ℝ)) * psEval (psDeriv c) t) +
      2 * psEval c t =
      (∑' m : ℕ, (2 * c m) * t ^ m) +
      ((∑' m : ℕ, (-(18 + 4 * (k : ℝ)) * psDeriv c m) * t ^ m) +
       (∑' m : ℕ, (-(4 * (m : ℝ) * psDeriv c m)) * t ^ m)) := by
    rw [hshift, psEval, psEval]
    have h1 : (∑' m : ℕ, (-(18 + 4 * (k : ℝ)) * psDeriv c m) * t ^ m) =
        -((18 + 4 * (k : ℝ)) * ∑' m : ℕ, psDeriv c m * t ^ m) := by
      rw [← tsum_mul_left, ← tsum_neg]
      exact tsum_congr fun m => by ring
    have h2 : (∑' m : ℕ, (-(4 * (m : ℝ) * psDeriv c m)) * t ^ m) =
        -(∑' m : ℕ, 4 * (m : ℝ) * psDeriv c m * t ^ m) := by
      rw [← tsum_neg]
      exact tsum_congr fun m => by ring
    have h3 : (∑' m : ℕ, (2 * c m) * t ^ m) = 2 * ∑' m : ℕ, c m * t ^ m := by
      rw [← tsum_mul_left]
      exact tsum_congr fun m => by ring
    rw [h1, h2, h3]
    ring
  rw [hleft, ← hs1.tsum_add hs2', ← hs0.tsum_add (hs1.add hs2')]
  refine tsum_congr fun m => ?_
  simp only [psDeriv]
  ring

private noncomputable def homCoeff (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => homCoeff k m / (((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 2 * (k : ℝ) + 9))

private lemma homCoeff_pos (k m : ℕ) : 0 < homCoeff k m := by
  induction m with
  | zero => simp [homCoeff]
  | succ m ih =>
    simp only [homCoeff]
    exact div_pos ih (by positivity)

private lemma homCoeff_bound (k m : ℕ) : |homCoeff k m| ≤ 1 / (m.factorial : ℝ) := by
  rw [abs_of_pos (homCoeff_pos k m)]
  induction m with
  | zero => simp [homCoeff]
  | succ m ih =>
    simp only [homCoeff, Nat.factorial_succ, Nat.cast_mul]
    have h1 : (1 : ℝ) ≤ 2 * (m : ℝ) + 2 * (k : ℝ) + 9 := by
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
    have h2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have h3 : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    calc homCoeff k m / (((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 2 * (k : ℝ) + 9))
        ≤ (1 / (m.factorial : ℝ)) / (((m + 1 : ℕ) : ℝ) * 1) := by gcongr
      _ = 1 / (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by field_simp

private noncomputable def homRadial (k : ℕ) : ℝ → ℝ := psEval (homCoeff k)

private lemma homRadial_contDiff (k : ℕ) : ContDiff ℝ ∞ (homRadial k) :=
  contDiff_top_psEval (homCoeff_bound k)

private lemma homRadial_pos (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ homRadial k t := by
  have hsum := summable_ps (homCoeff_bound k) t
  have hnn : ∀ m : ℕ, 0 ≤ homCoeff k m * t ^ m := fun m =>
    mul_nonneg (homCoeff_pos k m).le (pow_nonneg ht m)
  have hle : homCoeff k 0 * t ^ 0 ≤ ∑' m : ℕ, homCoeff k m * t ^ m :=
    hsum.le_tsum 0 (fun m _ => hnn m)
  simpa [homRadial, psEval, homCoeff] using hle

private lemma homRadial_ode (k : ℕ) (t : ℝ) :
    -(4 * t * deriv (deriv (homRadial k)) t + (18 + 4 * (k : ℝ)) * deriv (homRadial k) t) +
      2 * homRadial k t = 0 := by
  change -(4 * t * deriv (deriv (psEval (homCoeff k))) t +
      (18 + 4 * (k : ℝ)) * deriv (psEval (homCoeff k)) t) + 2 * psEval (homCoeff k) t = 0
  rw [ode_psEval (homCoeff_bound k) k t]
  have hz : ∀ m : ℕ, (2 * homCoeff k m -
      2 * ((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 2 * (k : ℝ) + 9) * homCoeff k (m + 1)) * t ^ m = 0 := by
    intro m
    simp only [homCoeff]
    have hne : ((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 2 * (k : ℝ) + 9) ≠ 0 := by positivity
    field_simp [hne]
    ring
  simp only [hz, tsum_zero]

private noncomputable def inhomCoeff (j k : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    if m < j then 0
    else if m = j then -1 / (2 * ((j + 1 : ℕ) : ℝ) * (2 * (j : ℝ) + 2 * (k : ℝ) + 9))
    else inhomCoeff j k m / (((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 2 * (k : ℝ) + 9))

private lemma inhomCoeff_bound (j k m : ℕ) :
    |inhomCoeff j k m| ≤ ((j + 1).factorial : ℝ) / (m.factorial : ℝ) := by
  induction m with
  | zero => simp only [inhomCoeff, abs_zero]; positivity
  | succ m ih =>
    simp only [inhomCoeff]
    split_ifs with h1 h2
    · simp only [abs_zero]; positivity
    · subst h2
      rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 2 * (k : ℝ) + 9))]
      have hden : (1 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 2 * (k : ℝ) + 9) := by
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hm2 : (1 : ℝ) ≤ 2 * (m : ℝ) + 2 * (k : ℝ) + 9 := by
          linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      have hdiv : 1 / (2 * ((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 2 * (k : ℝ) + 9)) ≤ 1 :=
        div_le_one_of_le₀ hden (by positivity)
      have hfac : ((m + 1).factorial : ℝ) / ((m + 1).factorial : ℝ) = 1 :=
        div_self (by positivity)
      linarith
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 2 * (k : ℝ) + 9))]
      rw [Nat.factorial_succ m, Nat.cast_mul]
      have hden : (1 : ℝ) ≤ 2 * (m : ℝ) + 2 * (k : ℝ) + 9 := by
        linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
      have h2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h3 : (0 : ℝ) < (m.factorial : ℝ) := by positivity
      calc |inhomCoeff j k m| / (((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 2 * (k : ℝ) + 9))
          ≤ (((j + 1).factorial : ℝ) / (m.factorial : ℝ)) / (((m + 1 : ℕ) : ℝ) * 1) := by gcongr
        _ = ((j + 1).factorial : ℝ) / (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by field_simp

private noncomputable def inhomRadial (j k : ℕ) : ℝ → ℝ := psEval (inhomCoeff j k)

private lemma inhomRadial_contDiff (j k : ℕ) : ContDiff ℝ ∞ (inhomRadial j k) :=
  contDiff_top_psEval (inhomCoeff_bound j k)

private lemma inhomRadial_ode (j k : ℕ) (t : ℝ) :
    -(4 * t * deriv (deriv (inhomRadial j k)) t + (18 + 4 * (k : ℝ)) * deriv (inhomRadial j k) t) +
      2 * inhomRadial j k t = t ^ j := by
  change -(4 * t * deriv (deriv (psEval (inhomCoeff j k))) t +
      (18 + 4 * (k : ℝ)) * deriv (psEval (inhomCoeff j k)) t) + 2 * psEval (inhomCoeff j k) t = t ^ j
  rw [ode_psEval (inhomCoeff_bound j k) k t]
  have hterm : ∀ m : ℕ, (2 * inhomCoeff j k m -
      2 * ((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 2 * (k : ℝ) + 9) * inhomCoeff j k (m + 1)) * t ^ m =
      if m = j then t ^ j else 0 := by
    intro m
    by_cases hmj : m = j
    · subst hmj
      rw [if_pos rfl]
      have hcz : inhomCoeff m k m = 0 := by
        cases m with
        | zero => rfl
        | succ n => simp [inhomCoeff]
      have hc1 : inhomCoeff m k (m + 1) =
          -1 / (2 * ((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 2 * (k : ℝ) + 9)) := by
        simp [inhomCoeff]
      rw [hcz, hc1]
      have hne : 2 * ((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 2 * (k : ℝ) + 9) ≠ 0 := by positivity
      field_simp [hne]
      ring
    · rw [if_neg hmj]
      by_cases hlt : m < j
      · have hcz : inhomCoeff j k m = 0 := by
          cases m with
          | zero => rfl
          | succ n => simp [inhomCoeff, show n < j by omega]
        have hc1 : inhomCoeff j k (m + 1) = 0 := by
          simp [inhomCoeff, hlt]
        rw [hcz, hc1]; ring
      · have hgt : ¬ m < j := hlt
        have hc1 : inhomCoeff j k (m + 1) =
            inhomCoeff j k m / (((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 2 * (k : ℝ) + 9)) := by
          simp [inhomCoeff, hgt, hmj]
        rw [hc1]
        have hne : ((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 2 * (k : ℝ) + 9) ≠ 0 := by positivity
        field_simp [hne]
        ring
  simp_rw [hterm]
  rw [tsum_ite_eq]

end PowerSeries

section HarmonicDecomp

private noncomputable def evalE (p : MvPolynomial (Fin 9) ℝ) (x : ℝ^9) : ℝ :=
  MvPolynomial.eval (fun i => x i) p

private lemma contDiff_evalE (p : MvPolynomial (Fin 9) ℝ) : ContDiff ℝ ∞ (evalE p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have heq : evalE (MvPolynomial.C a) = fun _ => a := by funext x; simp [evalE]
    rw [heq]; exact contDiff_const
  | add p q hp hq =>
    have heq : evalE (p + q) = fun x => evalE p x + evalE q x := by
      funext x; simp [evalE]
    rw [heq]; exact hp.add hq
  | mul_X p i hp =>
    have heq : evalE (p * MvPolynomial.X i) = fun x => evalE p x * coordCLM i x := by
      funext x; simp [evalE, coordCLM]
    rw [heq]
    exact hp.mul ((coordCLM i).contDiff.of_le le_top)

private lemma pderivE_evalE (i : Fin 9) (p : MvPolynomial (Fin 9) ℝ) (x : ℝ^9) :
    pderivE i (evalE p) x = evalE (MvPolynomial.pderiv i p) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have heq : evalE (MvPolynomial.C a) = fun _ => a := by funext y; simp [evalE]
    rw [heq, pderivE_const]
    simp [evalE]
  | add p q hp hq =>
    have heq : evalE (p + q) = fun y => evalE p y + evalE q y := by
      funext y; simp [evalE]
    rw [heq, pderivE_add ((contDiff_evalE p).differentiable (by simp)).differentiableAt
      ((contDiff_evalE q).differentiable (by simp)).differentiableAt, hp, hq]
    simp [evalE]
  | mul_X p j hp =>
    have heq : evalE (p * MvPolynomial.X j) = fun y => evalE p y * y j := by
      funext y; simp [evalE]
    have hdj : DifferentiableAt ℝ (fun y : ℝ^9 => y j) x := (coordCLM j).differentiableAt
    rw [heq, pderivE_mul ((contDiff_evalE p).differentiable (by simp)).differentiableAt hdj,
      hp, pderivE_coord]
    by_cases h : j = i
    · subst h
      simp [Derivation.leibniz, MvPolynomial.pderiv_X, evalE]
      ring
    · simp [Derivation.leibniz, MvPolynomial.pderiv_X, evalE, h]
      ring

private lemma weight_one_eq_sum (α : Fin 9 →₀ ℕ) :
    Finsupp.weight (1 : Fin 9 → ℕ) α = ∑ i : Fin 9, α i := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype]

private noncomputable def rSqPoly : MvPolynomial (Fin 9) ℝ :=
  ∑ i : Fin 9, MvPolynomial.X i ^ 2

private lemma evalE_rSqPoly (x : ℝ^9) : evalE rSqPoly x = ‖x‖ ^ 2 := by
  simp [evalE, rSqPoly, norm_sq_eq_sum]

private noncomputable def polyLap (p : MvPolynomial (Fin 9) ℝ) : MvPolynomial (Fin 9) ℝ :=
  ∑ i : Fin 9, MvPolynomial.pderiv i (MvPolynomial.pderiv i p)

private lemma laplacian_evalE (p : MvPolynomial (Fin 9) ℝ) (x : ℝ^9) :
    (Δ (evalE p)) x = evalE (polyLap p) x := by
  rw [laplacian_eq_sum_pderivE ((contDiff_evalE p).contDiffAt.of_le two_le_infty)]
  have hterm : ∀ i : Fin 9, pderivE i (pderivE i (evalE p)) x =
      evalE (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) x := by
    intro i
    have h1 : pderivE i (evalE p) = evalE (MvPolynomial.pderiv i p) := by
      funext y; exact pderivE_evalE i p y
    rw [h1, pderivE_evalE]
  simp_rw [hterm]
  simp [evalE, polyLap]

private lemma euler_homogeneous {p : MvPolynomial (Fin 9) ℝ} {k : ℕ}
    (hp : p.IsHomogeneous k) (x : ℝ^9) :
    ∑ i : Fin 9, x i * pderivE i (evalE p) x = (k : ℝ) * evalE p x := by
  simp_rw [pderivE_evalE]
  have hpoly : ∑ i : Fin 9, MvPolynomial.X i * MvPolynomial.pderiv i p = (k : ℝ) • p := by
    ext α
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
    have hterm : ∀ i : Fin 9, MvPolynomial.coeff α (MvPolynomial.X i * MvPolynomial.pderiv i p) =
        ((α i : ℕ) : ℝ) * MvPolynomial.coeff α p := by
      intro i
      by_cases h0 : α i = 0
      · rw [h0, Nat.cast_zero, zero_mul]
        rw [MvPolynomial.coeff_X_mul']
        simp [h0]
      · have hi : i ∈ α.support := Finsupp.mem_support_iff.mpr h0
        have hle : Finsupp.single i (1 : ℕ) ≤ α := by
          rw [Finsupp.single_le_iff]; omega
        rw [MvPolynomial.coeff_X_mul', if_pos hi, MvPolynomial.coeff_pderiv]
        have hadd : α - Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ) = α :=
          tsub_add_cancel_of_le hle
        rw [hadd]
        have hval : ((α - Finsupp.single i (1 : ℕ)) i : ℕ) + 1 = α i := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        rw [← hval]
        push_cast
        ring
    simp_rw [hterm, ← Finset.sum_mul]
    by_cases hcoeff : MvPolynomial.coeff α p = 0
    · rw [hcoeff, mul_zero, mul_zero]
    · have hdeg : ∑ i : Fin 9, α i = k := by
        rw [← weight_one_eq_sum]
        exact hp hcoeff
      rw [← Nat.cast_sum, hdeg]
  have hval := congrArg (fun q => evalE q x) hpoly
  simpa [evalE, smul_eq_mul] using hval

private noncomputable def fischerWeight (α : Fin 9 →₀ ℕ) : ℝ :=
  ∏ i : Fin 9, ((α i).factorial : ℝ)

private lemma fischerWeight_pos (α : Fin 9 →₀ ℕ) : 0 < fischerWeight α :=
  Finset.prod_pos fun _ _ => by positivity

private lemma fischerWeight_add_single (α : Fin 9 →₀ ℕ) (i : Fin 9) :
    fischerWeight (α + Finsupp.single i (1 : ℕ)) = ((α i : ℕ) + 1 : ℝ) * fischerWeight α := by
  simp only [fischerWeight]
  have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin 9))
    (fun j : Fin 9 => (((α + Finsupp.single i (1 : ℕ)) j).factorial : ℝ)) (Finset.mem_univ i)
  have h2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin 9))
    (fun j : Fin 9 => ((α j).factorial : ℝ)) (Finset.mem_univ i)
  rw [← h1, ← h2]
  have hrest : ∏ j ∈ (Finset.univ : Finset (Fin 9)).erase i,
        (((α + Finsupp.single i (1 : ℕ)) j).factorial : ℝ) =
      ∏ j ∈ (Finset.univ : Finset (Fin 9)).erase i, ((α j).factorial : ℝ) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Finsupp.single_eq_of_ne hne]
  rw [hrest]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  ring

private noncomputable def fischerInner (p q : MvPolynomial (Fin 9) ℝ) : ℝ :=
  ∑ α ∈ p.support, fischerWeight α * MvPolynomial.coeff α p * MvPolynomial.coeff α q

private lemma fischerInner_eq_sum {p q : MvPolynomial (Fin 9) ℝ} {S : Finset (Fin 9 →₀ ℕ)}
    (hS : p.support ⊆ S) :
    fischerInner p q = ∑ α ∈ S, fischerWeight α * MvPolynomial.coeff α p * MvPolynomial.coeff α q := by
  unfold fischerInner
  refine Finset.sum_subset hS fun α _ hα => ?_
  have h0 : MvPolynomial.coeff α p = 0 := MvPolynomial.notMem_support_iff.mp hα
  simp [h0]

private lemma fischerInner_add_left (p₁ p₂ q : MvPolynomial (Fin 9) ℝ) :
    fischerInner (p₁ + p₂) q = fischerInner p₁ q + fischerInner p₂ q := by
  let S := (p₁ + p₂).support ∪ p₁.support ∪ p₂.support
  rw [fischerInner_eq_sum (S := S) (by intro x hx; simp [S, hx]),
      fischerInner_eq_sum (S := S) (by intro x hx; simp [S, hx]),
      fischerInner_eq_sum (S := S) (by intro x hx; simp [S, hx]),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.coeff_add]; ring

private lemma fischerInner_add_right (p q₁ q₂ : MvPolynomial (Fin 9) ℝ) :
    fischerInner p (q₁ + q₂) = fischerInner p q₁ + fischerInner p q₂ := by
  simp only [fischerInner, MvPolynomial.coeff_add, mul_add, Finset.sum_add_distrib]

private lemma fischerInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 9) ℝ)
    (q : MvPolynomial (Fin 9) ℝ) :
    fischerInner (∑ a ∈ s, f a) q = ∑ a ∈ s, fischerInner (f a) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischerInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fischerInner_add_left, Finset.sum_insert ha, ih]

private lemma fischerInner_sum_right {ι : Type*} (s : Finset ι) (p : MvPolynomial (Fin 9) ℝ)
    (g : ι → MvPolynomial (Fin 9) ℝ) :
    fischerInner p (∑ a ∈ s, g a) = ∑ a ∈ s, fischerInner p (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischerInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fischerInner_add_right, Finset.sum_insert ha, ih]

private lemma fischerInner_X_mul (i : Fin 9) (p q : MvPolynomial (Fin 9) ℝ) :
    fischerInner (MvPolynomial.X i * p) q = fischerInner p (MvPolynomial.pderiv i q) := by
  let S : Finset (Fin 9 →₀ ℕ) := p.support.image (fun α => α + Finsupp.single i (1 : ℕ))
  have hsub : (MvPolynomial.X i * p).support ⊆ S := by
    intro β hβ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul'] at hβ
    split_ifs at hβ with hi
    · have hne : β i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have hle : Finsupp.single i (1 : ℕ) ≤ β := by
        rw [Finsupp.single_le_iff]; omega
      refine Finset.mem_image.mpr ⟨β - Finsupp.single i (1 : ℕ), ?_, tsub_add_cancel_of_le hle⟩
      exact MvPolynomial.mem_support_iff.mpr hβ
    · exact absurd rfl hβ
  rw [fischerInner_eq_sum hsub, Finset.sum_image]
  · unfold fischerInner
    refine Finset.sum_congr rfl fun α _ => ?_
    have hi : i ∈ (α + Finsupp.single i (1 : ℕ)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    have hcX : MvPolynomial.coeff (α + Finsupp.single i (1 : ℕ)) (MvPolynomial.X i * p) =
        MvPolynomial.coeff α p := by
      rw [MvPolynomial.coeff_X_mul', if_pos hi, add_tsub_cancel_right]
    rw [hcX, fischerWeight_add_single, MvPolynomial.coeff_pderiv]
    ring
  · intro a _ b _ hab
    exact add_right_cancel hab

private lemma fischerInner_rSq_mul (p q : MvPolynomial (Fin 9) ℝ) :
    fischerInner (rSqPoly * p) q = fischerInner p (polyLap q) := by
  simp only [rSqPoly, polyLap, Finset.sum_mul, fischerInner_sum_left, fischerInner_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq, mul_assoc, fischerInner_X_mul, fischerInner_X_mul]

private lemma fischerInner_self_eq_zero {p : MvPolynomial (Fin 9) ℝ}
    (h : fischerInner p p = 0) : p = 0 := by
  ext α
  rw [MvPolynomial.coeff_zero]
  by_contra hne
  have hmem : α ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
  have hnn : ∀ β ∈ p.support, 0 ≤ fischerWeight β * MvPolynomial.coeff β p * MvPolynomial.coeff β p := by
    intro β _
    have hw := (fischerWeight_pos β).le
    have hsq : 0 ≤ MvPolynomial.coeff β p * MvPolynomial.coeff β p := mul_self_nonneg _
    nlinarith
  have hpos : 0 < fischerWeight α * MvPolynomial.coeff α p * MvPolynomial.coeff α p := by
    have hw := fischerWeight_pos α
    have hsq : 0 < MvPolynomial.coeff α p * MvPolynomial.coeff α p := mul_self_pos.mpr hne
    nlinarith
  have hle : fischerWeight α * MvPolynomial.coeff α p * MvPolynomial.coeff α p ≤ fischerInner p p :=
    Finset.single_le_sum hnn hmem
  linarith

private lemma rSqPoly_ne_zero : rSqPoly ≠ 0 := by
  intro h
  have hval := congrArg (MvPolynomial.eval (fun _ : Fin 9 => (1 : ℝ))) h
  simp [rSqPoly] at hval

private lemma polyLap_rSq_mul_injective {p : MvPolynomial (Fin 9) ℝ}
    (h : polyLap (rSqPoly * p) = 0) : p = 0 := by
  have h0 : fischerInner (rSqPoly * p) (rSqPoly * p) = 0 := by
    rw [fischerInner_rSq_mul, h]
    simp [fischerInner]
  have hmul : rSqPoly * p = 0 := fischerInner_self_eq_zero h0
  exact (mul_eq_zero.mp hmul).resolve_left rSqPoly_ne_zero

private lemma isHomogeneous_rSqPoly : rSqPoly.IsHomogeneous 2 := by
  refine MvPolynomial.IsHomogeneous.sum univ _ _ fun i _ => ?_
  rw [sq]
  exact (MvPolynomial.isHomogeneous_X ℝ i).mul (MvPolynomial.isHomogeneous_X ℝ i)

private lemma isHomogeneous_pderiv {p : MvPolynomial (Fin 9) ℝ} {d : ℕ}
    (hp : p.IsHomogeneous (d + 1)) (i : Fin 9) :
    (MvPolynomial.pderiv i p).IsHomogeneous d := by
  intro α hα
  rw [MvPolynomial.coeff_pderiv] at hα
  have hc : MvPolynomial.coeff (α + Finsupp.single i (1 : ℕ)) p ≠ 0 := by
    intro h0; simp [h0] at hα
  have h1 : ∑ j : Fin 9, (α + Finsupp.single i (1 : ℕ)) j = d + 1 := by
    rw [← weight_one_eq_sum]; exact hp hc
  have hadd : ∑ j : Fin 9, (α + Finsupp.single i (1 : ℕ)) j = (∑ j : Fin 9, α j) + 1 := by
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [weight_one_eq_sum]
  omega

private lemma isHomogeneous_polyLap {p : MvPolynomial (Fin 9) ℝ} {d : ℕ}
    (hp : p.IsHomogeneous (d + 2)) : (polyLap p).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum univ _ _ fun i _ => ?_
  exact isHomogeneous_pderiv (isHomogeneous_pderiv hp i) i

private lemma finite_homogeneousSubmodule (d : ℕ) :
    Module.Finite ℝ (MvPolynomial.homogeneousSubmodule (Fin 9) ℝ d) := by
  classical
  let S : Finset (Fin 9 →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin 9 => Finset.range (d + 1)).image (fun f => Finsupp.equivFunOnFinite.symm f)
  let T : Finset (MvPolynomial (Fin 9) ℝ) :=
    (S.filter (fun α => Finsupp.weight (1 : Fin 9 → ℕ) α = d)).image (fun α => MvPolynomial.monomial α (1 : ℝ))
  refine Module.Finite.iff_fg.mpr ⟨T, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro p hp
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    have hdeg : Finsupp.weight (1 : Fin 9 → ℕ) α = d := (Finset.mem_filter.mp hα).2
    intro β hβ
    rw [MvPolynomial.coeff_monomial] at hβ
    split_ifs at hβ with h
    · subst h; exact hdeg
    · exact absurd rfl hβ
  · intro p hp
    have hp_hom : p.IsHomogeneous d := hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun α hα => ?_
    have hmem := MvPolynomial.mem_support_iff.mp hα
    have hdeg : Finsupp.weight (1 : Fin 9 → ℕ) α = d := hp_hom hmem
    have hle : ∀ i : Fin 9, α i < d + 1 := by
      intro i
      have hsum : ∑ j : Fin 9, α j = d := by rw [← weight_one_eq_sum]; exact hdeg
      have h1 : α i ≤ ∑ j : Fin 9, α j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hαS : α ∈ S := by
      refine Finset.mem_image.mpr ⟨fun i => α i, ?_, by ext i; rfl⟩
      exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (hle i)
    have hmonT : MvPolynomial.monomial α (1 : ℝ) ∈ T :=
      Finset.mem_image.mpr ⟨α, Finset.mem_filter.mpr ⟨hαS, hdeg⟩, rfl⟩
    have hsm : MvPolynomial.monomial α (MvPolynomial.coeff α p) =
        MvPolynomial.coeff α p • MvPolynomial.monomial α (1 : ℝ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr hmonT))

private lemma polyLap_rSq_mul_surjective (d : ℕ)
    (r : MvPolynomial (Fin 9) ℝ) (hr : r.IsHomogeneous d) :
    ∃ q : MvPolynomial (Fin 9) ℝ, q.IsHomogeneous d ∧ polyLap (rSqPoly * q) = r := by
  let V := MvPolynomial.homogeneousSubmodule (Fin 9) ℝ d
  have : Module.Finite ℝ V := finite_homogeneousSubmodule d
  let L : V →ₗ[ℝ] V := {
    toFun := fun x => ⟨polyLap (rSqPoly * x.1),
      isHomogeneous_polyLap (by
        have hmul := isHomogeneous_rSqPoly.mul x.2
        rwa [Nat.add_comm] at hmul)⟩
    map_add' := fun x y => by
      apply Subtype.ext
      simp only [Submodule.coe_add, mul_add, polyLap, map_add, Finset.sum_add_distrib]
    map_smul' := fun c x => by
      apply Subtype.ext
      simp only [SetLike.val_smul, mul_smul_comm, polyLap, Finset.smul_sum, RingHom.id_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.map_smul, Derivation.map_smul]
  }
  have hinj : Function.Injective L := by
    intro x y hxy
    have h0 : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h1 : polyLap (rSqPoly * (x.1 - y.1)) = 0 := congrArg Subtype.val h0
    have h2 : x.1 - y.1 = 0 := polyLap_rSq_mul_injective h1
    exact Subtype.ext (sub_eq_zero.mp h2)
  have hsurj : Function.Surjective L := LinearMap.surjective_of_injective hinj
  obtain ⟨⟨q, hq⟩, hLq⟩ := hsurj ⟨r, hr⟩
  exact ⟨q, hq, congrArg Subtype.val hLq⟩

private lemma exists_harmonic_decomp_homog :
    ∀ d : ℕ, ∀ p : MvPolynomial (Fin 9) ℝ, p.IsHomogeneous d →
      ∃ l : List (ℕ × ℕ × MvPolynomial (Fin 9) ℝ),
        (∀ item ∈ l, item.2.2.IsHomogeneous item.2.1 ∧ polyLap item.2.2 = 0) ∧
        p = (l.map (fun item => rSqPoly ^ item.1 * item.2.2)).sum := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro p hp
    match d with
    | 0 =>
      refine ⟨[(0, 0, p)], ?_, by simp⟩
      intro item hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      refine ⟨hp, ?_⟩
      ext α
      rw [polyLap, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
      have h0 : MvPolynomial.coeff (α + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) p = 0 := by
        by_contra hc
        have h1 : ∑ j : Fin 9, (α + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) j = 0 := by
          rw [← weight_one_eq_sum]; exact hp hc
        have h2 : ∑ j : Fin 9, (α + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) j =
            (∑ j : Fin 9, α j) + 2 := by
          simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        omega
      simp [h0]
    | 1 =>
      refine ⟨[(0, 1, p)], ?_, by simp⟩
      intro item hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      refine ⟨hp, ?_⟩
      ext α
      rw [polyLap, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
      have h0 : MvPolynomial.coeff (α + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) p = 0 := by
        by_contra hc
        have h1 : ∑ j : Fin 9, (α + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) j = 1 := by
          rw [← weight_one_eq_sum]; exact hp hc
        have h2 : ∑ j : Fin 9, (α + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) j =
            (∑ j : Fin 9, α j) + 2 := by
          simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        omega
      simp [h0]
    | d' + 2 =>
      have hlap_hom : (polyLap p).IsHomogeneous d' := isHomogeneous_polyLap hp
      obtain ⟨q, hq_hom, hq_eq⟩ := polyLap_rSq_mul_surjective d' (polyLap p) hlap_hom
      let h := p - rSqPoly * q
      have hmul_hom : (rSqPoly * q).IsHomogeneous (d' + 2) := by
        have := isHomogeneous_rSqPoly.mul hq_hom; rwa [Nat.add_comm] at this
      have hh_hom : h.IsHomogeneous (d' + 2) := hp.sub hmul_hom
      have hh_lap : polyLap h = 0 := by
        simp only [h, polyLap, map_sub, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr hq_eq.symm
      obtain ⟨l, hl_prop, hl_eq⟩ := ih d' (by omega) q hq_hom
      refine ⟨(0, d' + 2, h) :: l.map (fun item => (item.1 + 1, item.2.1, item.2.2)), ?_, ?_⟩
      · intro item hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact ⟨hh_hom, hh_lap⟩
        · obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hmem'
          exact hl_prop orig horig
      · simp only [List.map_cons, List.sum_cons, pow_zero, one_mul, List.map_map]
        have hsum : (l.map ((fun item : ℕ × ℕ × MvPolynomial (Fin 9) ℝ => rSqPoly ^ item.1 * item.2.2) ∘
            fun item => (item.1 + 1, item.2.1, item.2.2))).sum =
            rSqPoly * (l.map (fun item => rSqPoly ^ item.1 * item.2.2)).sum := by
          clear hl_eq hl_prop
          induction l with
          | nil => simp
          | cons a t iht =>
            simp only [List.map_cons, List.sum_cons, Function.comp_apply, pow_succ', mul_assoc, mul_add]
            rw [iht]
        rw [hsum, ← hl_eq]
        dsimp [h]
        ring

private lemma exists_harmonic_decomp (p : MvPolynomial (Fin 9) ℝ) :
    ∃ l : List (ℕ × ℕ × MvPolynomial (Fin 9) ℝ),
      (∀ item ∈ l, item.2.2.IsHomogeneous item.2.1 ∧ polyLap item.2.2 = 0) ∧
      p = (l.map (fun item => rSqPoly ^ item.1 * item.2.2)).sum := by
  have hp : p = ∑ d ∈ range (p.totalDegree + 1), p.homogeneousComponent d := by
    rw [MvPolynomial.sum_homogeneousComponent]
  have hstep : ∀ s : Finset ℕ,
      ∃ l : List (ℕ × ℕ × MvPolynomial (Fin 9) ℝ),
        (∀ item ∈ l, item.2.2.IsHomogeneous item.2.1 ∧ polyLap item.2.2 = 0) ∧
        ∑ d ∈ s, p.homogeneousComponent d = (l.map (fun item => rSqPoly ^ item.1 * item.2.2)).sum := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simp⟩
    | insert d s hd ih =>
      obtain ⟨l₁, hl₁_p, hl₁_e⟩ := exists_harmonic_decomp_homog d (p.homogeneousComponent d)
        (MvPolynomial.homogeneousComponent_isHomogeneous d p)
      obtain ⟨l₂, hl₂_p, hl₂_e⟩ := ih
      refine ⟨l₁ ++ l₂, ?_, ?_⟩
      · intro item hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hl₁_p item h1
        · exact hl₂_p item h2
      · rw [Finset.sum_insert hd, hl₁_e, hl₂_e, List.map_append, List.sum_append]
  obtain ⟨l, hl_p, hl_e⟩ := hstep (range (p.totalDegree + 1))
  exact ⟨l, hl_p, hp.trans hl_e⟩

private lemma contDiff_list_sum {α : Type*} (l : List α) (f : α → ℝ^9 → ℝ)
    (hf : ∀ a ∈ l, ContDiff ℝ ∞ (f a)) :
    ContDiff ℝ ∞ (fun x => (l.map (fun a => f a x)).sum) := by
  induction l with
  | nil => simpa using contDiff_const (c := (0 : ℝ))
  | cons a t iht =>
    have heq : (fun x => ((a :: t).map (fun b => f b x)).sum) =
        fun x => f a x + (t.map (fun b => f b x)).sum := by funext x; simp
    rw [heq]
    exact (hf a (List.mem_cons_self ..)).add (iht fun b hb => hf b (List.mem_cons_of_mem _ hb))

private lemma laplacian_list_sum {α : Type*} (l : List α) (f : α → ℝ^9 → ℝ)
    (hf : ∀ a ∈ l, ContDiff ℝ ∞ (f a)) (x : ℝ^9) :
    (Δ (fun y => (l.map (fun a => f a y)).sum)) x = (l.map (fun a => (Δ (f a)) x)).sum := by
  induction l with
  | nil => simp [laplacian_const]
  | cons a t iht =>
    have hcd_a : ContDiffAt ℝ 2 (f a) x :=
      ((hf a (List.mem_cons_self ..)).of_le two_le_infty).contDiffAt
    have hcd_t : ContDiffAt ℝ 2 (fun y => (t.map (fun b => f b y)).sum) x :=
      ((contDiff_list_sum t f (fun b hb => hf b (List.mem_cons_of_mem _ hb))).of_le two_le_infty).contDiffAt
    have heq : (fun y => ((a :: t).map (fun b => f b y)).sum) =
        fun y => f a y + (t.map (fun b => f b y)).sum := by funext y; simp
    rw [heq, laplacian_add_fn hcd_a hcd_t, List.map_cons, List.sum_cons,
      iht (fun b hb => hf b (List.mem_cons_of_mem _ hb))]

private lemma poly_hom_solver (R : ℝ) (Q : MvPolynomial (Fin 9) ℝ) :
    ∃ u : ℝ^9 → ℝ, ContDiff ℝ ∞ u ∧
      (∀ x : ℝ^9, -(Δ u) x + 2 * u x = 0) ∧
      (∀ x : ℝ^9, ‖x‖ = R → u x = evalE Q x) := by
  obtain ⟨l, hl_prop, hl_eq⟩ := exists_harmonic_decomp Q
  let term : ℕ × ℕ × MvPolynomial (Fin 9) ℝ → ℝ^9 → ℝ := fun item x =>
    (R ^ (2 * item.1) / homRadial item.2.1 (R ^ 2)) * homRadial item.2.1 (‖x‖ ^ 2) * evalE item.2.2 x
  let u : ℝ^9 → ℝ := fun x => (l.map (fun item => term item x)).sum
  have hterm_cd : ∀ item ∈ l, ContDiff ℝ ∞ (term item) := by
    intro item _
    exact ((contDiff_const.mul ((homRadial_contDiff item.2.1).comp contDiff_norm_sq)).mul
      (contDiff_evalE item.2.2))
  have hu_cd : ContDiff ℝ ∞ u := contDiff_list_sum l term hterm_cd
  have hterm_pde : ∀ item ∈ l, ∀ x : ℝ^9, -(Δ (term item)) x + 2 * term item x = 0 := by
    intro item hmem x
    obtain ⟨hhom, hlap⟩ := hl_prop item hmem
    let c : ℝ := R ^ (2 * item.1) / homRadial item.2.1 (R ^ 2)
    have hsm : term item = c • (fun y => homRadial item.2.1 (‖y‖ ^ 2) * evalE item.2.2 y) := by
      funext y; simp [term, c, mul_assoc]
    rw [hsm]
    have hbase_cd : ContDiff ℝ 2 (fun y : ℝ^9 => homRadial item.2.1 (‖y‖ ^ 2) * evalE item.2.2 y) :=
      (((homRadial_contDiff item.2.1).of_le two_le_infty).comp (contDiff_norm_sq.of_le two_le_infty)).mul
        ((contDiff_evalE item.2.2).of_le two_le_infty)
    rw [laplacian_smul c hbase_cd.contDiffAt]
    have hL := laplacian_radial_mul_harmonic
      ((homRadial_contDiff item.2.1).of_le two_le_infty)
      ((contDiff_evalE item.2.2).of_le two_le_infty)
      (euler_homogeneous hhom)
      (fun y => by rw [laplacian_evalE, hlap]; simp [evalE]) x
    rw [hL]
    have hode := homRadial_ode item.2.1 (‖x‖ ^ 2)
    simp only [Pi.smul_apply, smul_eq_mul]
    calc -(c * ((4 * ‖x‖ ^ 2 * deriv (deriv (homRadial item.2.1)) (‖x‖ ^ 2) +
            (18 + 4 * (item.2.1 : ℝ)) * deriv (homRadial item.2.1) (‖x‖ ^ 2)) *
          evalE item.2.2 x)) +
        2 * (c * (homRadial item.2.1 (‖x‖ ^ 2) * evalE item.2.2 x))
        = c * ((-(4 * ‖x‖ ^ 2 * deriv (deriv (homRadial item.2.1)) (‖x‖ ^ 2) +
            (18 + 4 * (item.2.1 : ℝ)) * deriv (homRadial item.2.1) (‖x‖ ^ 2)) +
          2 * homRadial item.2.1 (‖x‖ ^ 2)) * evalE item.2.2 x) := by ring
      _ = c * (0 * evalE item.2.2 x) := by rw [hode]
      _ = 0 := by ring
  refine ⟨u, hu_cd, ?_, ?_⟩
  · intro x
    rw [laplacian_list_sum l term hterm_cd x]
    change -(l.map (fun item => (Δ (term item)) x)).sum + 2 * (l.map (fun item => term item x)).sum = 0
    clear hl_eq hl_prop hu_cd hterm_cd
    induction l with
    | nil => simp
    | cons a t iht =>
      simp only [List.map_cons, List.sum_cons]
      have ha := hterm_pde a (List.mem_cons_self ..) x
      have ht := iht (fun b hb => hterm_pde b (List.mem_cons_of_mem _ hb))
      linarith
  · intro x hx
    have hQ : evalE Q x = (l.map (fun item => (R ^ 2) ^ item.1 * evalE item.2.2 x)).sum := by
      rw [hl_eq]
      clear hl_eq hl_prop hu_cd hterm_cd hterm_pde
      induction l with
      | nil => simp [evalE]
      | cons a t iht =>
        simp only [List.map_cons, List.sum_cons, evalE, map_add, map_mul, map_pow]
        have hr : MvPolynomial.eval (fun i => x i) rSqPoly = R ^ 2 := by
          have := evalE_rSqPoly x; rw [hx] at this; exact this
        rw [hr]
        simp only [evalE] at iht
        rw [iht]
    rw [hQ]
    dsimp [u]
    congr 1
    refine List.map_congr_left fun item _ => ?_
    dsimp [term]
    rw [hx]
    have hpos : homRadial item.2.1 (R ^ 2) ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (homRadial_pos item.2.1 (sq_nonneg R))).ne'
    rw [pow_mul]
    field_simp [hpos]

private lemma poly_inhom_solver (R : ℝ) (P : MvPolynomial (Fin 9) ℝ) :
    ∃ u : ℝ^9 → ℝ, ContDiff ℝ ∞ u ∧
      (∀ x : ℝ^9, -(Δ u) x + 2 * u x = evalE P x) ∧
      (∀ x : ℝ^9, ‖x‖ = R → u x = 0) := by
  obtain ⟨l, hl_prop, hl_eq⟩ := exists_harmonic_decomp P
  let term : ℕ × ℕ × MvPolynomial (Fin 9) ℝ → ℝ^9 → ℝ := fun item x =>
    (inhomRadial item.1 item.2.1 (‖x‖ ^ 2) -
      (inhomRadial item.1 item.2.1 (R ^ 2) / homRadial item.2.1 (R ^ 2)) *
        homRadial item.2.1 (‖x‖ ^ 2)) * evalE item.2.2 x
  let u : ℝ^9 → ℝ := fun x => (l.map (fun item => term item x)).sum
  have hterm_cd : ∀ item ∈ l, ContDiff ℝ ∞ (term item) := by
    intro item _
    exact ((((inhomRadial_contDiff item.1 item.2.1).comp contDiff_norm_sq).sub
      (contDiff_const.mul ((homRadial_contDiff item.2.1).comp contDiff_norm_sq))).mul
      (contDiff_evalE item.2.2))
  have hu_cd : ContDiff ℝ ∞ u := by
    clear hl_eq hl_prop
    induction l with
    | nil => simpa [u] using contDiff_const (c := (0 : ℝ))
    | cons a t iht =>
      have heq : (fun x => ((a :: t).map (fun item => term item x)).sum) =
          fun x => term a x + (t.map (fun item => term item x)).sum := by funext x; simp
      change ContDiff ℝ ∞ (fun x => ((a :: t).map (fun item => term item x)).sum)
      rw [heq]
      exact (hterm_cd a (List.mem_cons_self ..)).add (iht fun b hb => hterm_cd b (List.mem_cons_of_mem _ hb))
  have hterm_pde : ∀ item ∈ l, ∀ x : ℝ^9,
      -(Δ (term item)) x + 2 * term item x = (‖x‖ ^ 2) ^ item.1 * evalE item.2.2 x := by
    intro item hmem x
    obtain ⟨hhom, hlap⟩ := hl_prop item hmem
    let c : ℝ := inhomRadial item.1 item.2.1 (R ^ 2) / homRadial item.2.1 (R ^ 2)
    let φ : ℝ → ℝ := fun t => inhomRadial item.1 item.2.1 t - c * homRadial item.2.1 t
    have hφ_cd : ContDiff ℝ 2 φ :=
      ((inhomRadial_contDiff item.1 item.2.1).of_le two_le_infty).sub
        (contDiff_const.mul ((homRadial_contDiff item.2.1).of_le two_le_infty))
    have hL := laplacian_radial_mul_harmonic hφ_cd ((contDiff_evalE item.2.2).of_le two_le_infty)
      (euler_homogeneous hhom) (fun y => by rw [laplacian_evalE, hlap]; simp [evalE]) x
    have hφ' : deriv φ = fun t => deriv (inhomRadial item.1 item.2.1) t - c * deriv (homRadial item.2.1) t := by
      funext t
      have d1 := ((inhomRadial_contDiff item.1 item.2.1).differentiable (by simp)).differentiableAt (x := t)
      have d2 := ((homRadial_contDiff item.2.1).differentiable (by simp)).differentiableAt (x := t)
      have hsub := d1.hasDerivAt.sub (d2.hasDerivAt.const_mul c)
      exact hsub.deriv
    have hφ'' : deriv (deriv φ) (‖x‖ ^ 2) =
        deriv (deriv (inhomRadial item.1 item.2.1)) (‖x‖ ^ 2) -
        c * deriv (deriv (homRadial item.2.1)) (‖x‖ ^ 2) := by
      rw [hφ']
      have d1 := ((contDiff_succ_iff_deriv.mp ((inhomRadial_contDiff item.1 item.2.1).of_le two_le_infty)).2.2.differentiable one_ne_zero).differentiableAt (x := ‖x‖ ^ 2)
      have d2 := ((contDiff_succ_iff_deriv.mp ((homRadial_contDiff item.2.1).of_le two_le_infty)).2.2.differentiable one_ne_zero).differentiableAt (x := ‖x‖ ^ 2)
      exact (d1.hasDerivAt.sub (d2.hasDerivAt.const_mul c)).deriv
    change -(Δ (fun y => φ (‖y‖ ^ 2) * evalE item.2.2 y)) x + 2 * (φ (‖x‖ ^ 2) * evalE item.2.2 x) = _
    rw [hL, hφ'', hφ']
    have h1 := inhomRadial_ode item.1 item.2.1 (‖x‖ ^ 2)
    have h2 := homRadial_ode item.2.1 (‖x‖ ^ 2)
    dsimp [φ]
    calc -((4 * ‖x‖ ^ 2 * (deriv (deriv (inhomRadial item.1 item.2.1)) (‖x‖ ^ 2) -
            c * deriv (deriv (homRadial item.2.1)) (‖x‖ ^ 2)) +
          (18 + 4 * (item.2.1 : ℝ)) * (deriv (inhomRadial item.1 item.2.1) (‖x‖ ^ 2) -
            c * deriv (homRadial item.2.1) (‖x‖ ^ 2))) * evalE item.2.2 x) +
          2 * ((inhomRadial item.1 item.2.1 (‖x‖ ^ 2) - c * homRadial item.2.1 (‖x‖ ^ 2)) * evalE item.2.2 x)
        = ((-(4 * ‖x‖ ^ 2 * deriv (deriv (inhomRadial item.1 item.2.1)) (‖x‖ ^ 2) +
              (18 + 4 * (item.2.1 : ℝ)) * deriv (inhomRadial item.1 item.2.1) (‖x‖ ^ 2)) +
            2 * inhomRadial item.1 item.2.1 (‖x‖ ^ 2)) -
          c * (-(4 * ‖x‖ ^ 2 * deriv (deriv (homRadial item.2.1)) (‖x‖ ^ 2) +
              (18 + 4 * (item.2.1 : ℝ)) * deriv (homRadial item.2.1) (‖x‖ ^ 2)) +
            2 * homRadial item.2.1 (‖x‖ ^ 2))) * evalE item.2.2 x := by ring
      _ = ((‖x‖ ^ 2) ^ item.1 - c * 0) * evalE item.2.2 x := by rw [h1, h2]
      _ = (‖x‖ ^ 2) ^ item.1 * evalE item.2.2 x := by ring
  refine ⟨u, hu_cd, ?_, ?_⟩
  · intro x
    have hP : evalE P x = (l.map (fun item => (‖x‖ ^ 2) ^ item.1 * evalE item.2.2 x)).sum := by
      rw [hl_eq]
      clear hl_eq hl_prop hu_cd hterm_cd hterm_pde
      induction l with
      | nil => simp [evalE]
      | cons a t iht =>
        simp only [List.map_cons, List.sum_cons, evalE, map_add, map_mul, map_pow]
        have hr : MvPolynomial.eval (fun i => x i) rSqPoly = ‖x‖ ^ 2 := evalE_rSqPoly x
        rw [hr]
        simp only [evalE] at iht
        rw [iht]
    rw [laplacian_list_sum l term hterm_cd x, hP]
    change -(l.map (fun item => (Δ (term item)) x)).sum + 2 * (l.map (fun item => term item x)).sum = _
    clear hl_eq hl_prop hu_cd hterm_cd hP
    induction l with
    | nil => simp
    | cons a t iht =>
      simp only [List.map_cons, List.sum_cons]
      have ha := hterm_pde a (List.mem_cons_self ..) x
      have ht := iht (fun b hb => hterm_pde b (List.mem_cons_of_mem _ hb))
      linarith
  · intro x hx
    dsimp [u]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨item, _, rfl⟩ := List.mem_map.mp hy
    dsimp [term]
    rw [hx]
    have hpos : homRadial item.2.1 (R ^ 2) ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (homRadial_pos item.2.1 (sq_nonneg R))).ne'
    field_simp [hpos]
    ring

private lemma poly_dirichlet_solver (R : ℝ)
    (Q P : MvPolynomial (Fin 9) ℝ) :
    ∃ u : ℝ^9 → ℝ, ContDiff ℝ ∞ u ∧
      (∀ x : ℝ^9, -(Δ u) x + 2 * u x = evalE P x) ∧
      (∀ x : ℝ^9, ‖x‖ = R → u x = evalE Q x) := by
  obtain ⟨u₁, h1_cd, h1_pde, h1_bd⟩ := poly_hom_solver R Q
  obtain ⟨u₂, h2_cd, h2_pde, h2_bd⟩ := poly_inhom_solver R P
  refine ⟨fun x => u₁ x + u₂ x, h1_cd.add h2_cd, ?_, ?_⟩
  · intro x
    rw [laplacian_add_fn ((h1_cd.of_le two_le_infty).contDiffAt) ((h2_cd.of_le two_le_infty).contDiffAt)]
    linarith [h1_pde x, h2_pde x]
  · intro x hx
    dsimp only
    rw [h1_bd x hx, h2_bd x hx, add_zero]

end HarmonicDecomp

section GaussianApprox

open MeasureTheory

private noncomputable def g1D (δ t : ℝ) : ℝ :=
  (δ / Real.sqrt Real.pi) * Real.exp (-(δ ^ 2) * t ^ 2)

private lemma g1D_pos {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 < g1D δ t := by
  unfold g1D
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  positivity

private lemma g1D_even (δ t : ℝ) : g1D δ (-t) = g1D δ t := by
  simp [g1D]

private lemma integrable_g1D {δ : ℝ} (hδ : 0 < δ) : Integrable (g1D δ) :=
  (integrable_exp_neg_mul_sq (by positivity : 0 < δ ^ 2)).const_mul (δ / Real.sqrt Real.pi)

private lemma integral_g1D {δ : ℝ} (hδ : 0 < δ) : ∫ t : ℝ, g1D δ t = 1 := by
  unfold g1D
  rw [integral_const_mul, integral_gaussian (δ ^ 2)]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Real.sqrt_div hpi.le, Real.sqrt_sq hδ.le]
  have hs : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  field_simp [hδ.ne', hs]

private lemma g1D_tail {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) :
    ∫ t : ℝ, {s : ℝ | r ≤ |s|}.indicator (g1D δ) t ≤
      Real.sqrt 2 * Real.exp (-(δ ^ 2) * r ^ 2 / 2) := by
  let h : ℝ → ℝ := fun t =>
    (δ / Real.sqrt Real.pi) * Real.exp (-(δ ^ 2) * r ^ 2 / 2) * Real.exp (-(δ ^ 2 / 2) * t ^ 2)
  have hh_int : Integrable h :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < δ ^ 2 / 2)).const_mul _
  have hmeas : MeasurableSet {s : ℝ | r ≤ |s|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hf_int : Integrable ({s : ℝ | r ≤ |s|}.indicator (g1D δ)) :=
    (integrable_g1D hδ).indicator hmeas
  have hle : ∀ t : ℝ, {s : ℝ | r ≤ |s|}.indicator (g1D δ) t ≤ h t := by
    intro t
    by_cases ht : r ≤ |t|
    · rw [Set.indicator_of_mem (show t ∈ {s : ℝ | r ≤ |s|} from ht)]
      unfold g1D h
      have hsq : r ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]
        exact sq_le_sq' (by linarith [abs_nonneg t]) ht
      have hexp : Real.exp (-(δ ^ 2) * t ^ 2) ≤
          Real.exp (-(δ ^ 2) * r ^ 2 / 2) * Real.exp (-(δ ^ 2 / 2) * t ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg δ]
      have hc : 0 ≤ δ / Real.sqrt Real.pi := by positivity
      calc (δ / Real.sqrt Real.pi) * Real.exp (-(δ ^ 2) * t ^ 2)
          ≤ (δ / Real.sqrt Real.pi) * (Real.exp (-(δ ^ 2) * r ^ 2 / 2) *
              Real.exp (-(δ ^ 2 / 2) * t ^ 2)) := mul_le_mul_of_nonneg_left hexp hc
        _ = (δ / Real.sqrt Real.pi) * Real.exp (-(δ ^ 2) * r ^ 2 / 2) *
              Real.exp (-(δ ^ 2 / 2) * t ^ 2) := by ring
    · rw [Set.indicator_of_notMem (show t ∉ {s : ℝ | r ≤ |s|} from ht)]
      unfold h
      have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      positivity
  calc ∫ t : ℝ, {s : ℝ | r ≤ |s|}.indicator (g1D δ) t
      ≤ ∫ t : ℝ, h t := integral_mono hf_int hh_int hle
    _ = Real.sqrt 2 * Real.exp (-(δ ^ 2) * r ^ 2 / 2) := by
      dsimp [h]
      rw [integral_const_mul, integral_gaussian (δ ^ 2 / 2)]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hs : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
      have hdiv : Real.pi / (δ ^ 2 / 2) = 2 * Real.pi / δ ^ 2 := by ring
      rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_sq hδ.le]
      field_simp [hδ.ne', hs]

private noncomputable def gauss9 (δ : ℝ) (u : Fin 9 → ℝ) : ℝ :=
  ∏ i : Fin 9, g1D δ (u i)

private lemma gauss9_eq (δ : ℝ) (u : Fin 9 → ℝ) :
    gauss9 δ u = (δ / Real.sqrt Real.pi) ^ 9 * Real.exp (-(δ ^ 2) * ∑ i : Fin 9, (u i) ^ 2) := by
  unfold gauss9 g1D
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.mul_sum]

private lemma gauss9_pos {δ : ℝ} (hδ : 0 < δ) (u : Fin 9 → ℝ) : 0 < gauss9 δ u :=
  Finset.prod_pos fun i _ => g1D_pos hδ (u i)

private lemma gauss9_neg (δ : ℝ) (u : Fin 9 → ℝ) : gauss9 δ (-u) = gauss9 δ u := by
  simp [gauss9, g1D_even]

private lemma continuous_gauss9 (δ : ℝ) : Continuous (gauss9 δ) := by
  unfold gauss9 g1D
  exact continuous_finsetProd _ fun i _ =>
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul ((continuous_apply i).pow 2)))

private lemma integrable_gauss9 {δ : ℝ} (hδ : 0 < δ) : Integrable (gauss9 δ) := by
  change Integrable (fun u : Fin 9 → ℝ => ∏ i : Fin 9, g1D δ (u i))
    (Measure.pi fun _ : Fin 9 => (volume : Measure ℝ))
  exact Integrable.fintype_prod fun _ => integrable_g1D hδ

private lemma integral_gauss9 {δ : ℝ} (hδ : 0 < δ) : ∫ u : Fin 9 → ℝ, gauss9 δ u = 1 := by
  change ∫ u : Fin 9 → ℝ, (∏ i : Fin 9, g1D δ (u i)) ∂(Measure.pi fun _ : Fin 9 => (volume : Measure ℝ)) = 1
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  simp [integral_g1D hδ]

private lemma gauss9_tail {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∫ u : Fin 9 → ℝ, {w : Fin 9 → ℝ | η ≤ ‖WithLp.toLp 2 w‖}.indicator (gauss9 δ) u ≤
      9 * Real.sqrt 2 * Real.exp (-(δ ^ 2) * (η / 3) ^ 2 / 2) := by
  let f1 : Fin 9 → Fin 9 → ℝ → ℝ := fun i j t =>
    if j = i then {s : ℝ | η / 3 ≤ |s|}.indicator (g1D δ) t else g1D δ t
  let term : Fin 9 → (Fin 9 → ℝ) → ℝ := fun i u => ∏ j : Fin 9, f1 i j (u j)
  have hmeas1 : MeasurableSet {s : ℝ | η / 3 ≤ |s|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hmeas9 : MeasurableSet {w : Fin 9 → ℝ | η ≤ ‖WithLp.toLp 2 w‖} :=
    measurableSet_le measurable_const (continuous_norm.comp (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous).measurable
  have hterm_int : ∀ i : Fin 9, Integrable (term i) := by
    intro i
    change Integrable (fun u : Fin 9 → ℝ => ∏ j : Fin 9, f1 i j (u j))
      (Measure.pi fun _ : Fin 9 => (volume : Measure ℝ))
    refine Integrable.fintype_prod fun j => ?_
    by_cases hji : j = i
    · have : f1 i j = {s : ℝ | η / 3 ≤ |s|}.indicator (g1D δ) := by funext t; simp [f1, hji]
      rw [this]; exact (integrable_g1D hδ).indicator hmeas1
    · have : f1 i j = g1D δ := by funext t; simp [f1, hji]
      rw [this]; exact integrable_g1D hδ
  have hlhs_int : Integrable ({w : Fin 9 → ℝ | η ≤ ‖WithLp.toLp 2 w‖}.indicator (gauss9 δ)) :=
    (integrable_gauss9 hδ).indicator hmeas9
  have hle : ∀ u : Fin 9 → ℝ,
      {w : Fin 9 → ℝ | η ≤ ‖WithLp.toLp 2 w‖}.indicator (gauss9 δ) u ≤ ∑ i : Fin 9, term i u := by
    intro u
    have hterm_nn : ∀ i : Fin 9, 0 ≤ term i u := fun i =>
      Finset.prod_nonneg fun j _ => by
        dsimp [f1]; split_ifs
        · exact Set.indicator_nonneg (fun _ _ => (g1D_pos hδ _).le) _
        · exact (g1D_pos hδ (u j)).le
    by_cases hu : η ≤ ‖WithLp.toLp 2 u‖
    · rw [Set.indicator_of_mem (show u ∈ {w : Fin 9 → ℝ | η ≤ ‖WithLp.toLp 2 w‖} from hu)]
      have hsq : η ^ 2 ≤ ∑ i : Fin 9, (u i) ^ 2 := by
        have h1 : η ^ 2 ≤ ‖WithLp.toLp 2 u‖ ^ 2 := sq_le_sq' (by linarith) hu
        rwa [norm_sq_eq_sum] at h1
      have hex : ∃ i : Fin 9, η / 3 ≤ |u i| := by
        by_contra hall
        push Not at hall
        have hsum_lt : ∑ i : Fin 9, (u i) ^ 2 < 9 * (η / 3) ^ 2 := by
          have hcard : (9 : ℝ) * (η / 3) ^ 2 = ∑ _i : Fin 9, (η / 3) ^ 2 := by simp
          rw [hcard]
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
          have hi := hall i
          rw [← sq_abs (u i)]
          exact sq_lt_sq' (by linarith [abs_nonneg (u i)]) hi
        nlinarith
      obtain ⟨i₀, hi₀⟩ := hex
      have heq : term i₀ u = gauss9 δ u := by
        unfold term gauss9
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp [f1]
        by_cases hji : j = i₀
        · subst hji; simp [Set.indicator_of_mem (show u j ∈ {s : ℝ | η / 3 ≤ |s|} from hi₀)]
        · simp [hji]
      rw [← heq]
      exact Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ i₀)
    · rw [Set.indicator_of_notMem (show u ∉ {w : Fin 9 → ℝ | η ≤ ‖WithLp.toLp 2 w‖} from hu)]
      exact Finset.sum_nonneg fun i _ => hterm_nn i
  calc ∫ u : Fin 9 → ℝ, {w : Fin 9 → ℝ | η ≤ ‖WithLp.toLp 2 w‖}.indicator (gauss9 δ) u
      ≤ ∫ u : Fin 9 → ℝ, ∑ i : Fin 9, term i u :=
        integral_mono hlhs_int (integrable_finsetSum _ fun i _ => hterm_int i) hle
    _ = ∑ i : Fin 9, ∫ u : Fin 9 → ℝ, term i u :=
        integral_finsetSum _ fun i _ => hterm_int i
    _ ≤ ∑ _i : Fin 9, Real.sqrt 2 * Real.exp (-(δ ^ 2) * (η / 3) ^ 2 / 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      change ∫ u : Fin 9 → ℝ, (∏ j : Fin 9, f1 i j (u j))
        ∂(Measure.pi fun _ : Fin 9 => (volume : Measure ℝ)) ≤ _
      rw [MeasureTheory.integral_fintype_prod_eq_prod (f := f1 i)]
      have hprod : (∏ j : Fin 9, ∫ t : ℝ, f1 i j t) =
          ∫ t : ℝ, {s : ℝ | η / 3 ≤ |s|}.indicator (g1D δ) t := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin 9 => ∫ t : ℝ, f1 i j t) (Finset.mem_univ i)]
        have h1 : ∏ j ∈ Finset.univ.erase i, ∫ t : ℝ, f1 i j t = 1 := by
          refine Finset.prod_eq_one fun j hj => ?_
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          have : f1 i j = g1D δ := by funext t; simp [f1, hne]
          rw [this]; exact integral_g1D hδ
        rw [h1, mul_one]
        have : f1 i i = {s : ℝ | η / 3 ≤ |s|}.indicator (g1D δ) := by funext t; simp [f1]
        rw [this]
      rw [hprod]
      exact g1D_tail hδ (by positivity)
    _ = 9 * Real.sqrt 2 * Real.exp (-(δ ^ 2) * (η / 3) ^ 2 / 2) := by simp; ring

private noncomputable def conv9 (Φ : ℝ^9 → ℝ) (δ : ℝ) (x : ℝ^9) : ℝ :=
  ∫ u : Fin 9 → ℝ, Φ (x - WithLp.toLp 2 u) * gauss9 δ u

private lemma bounded_of_zero_outside {Φ : ℝ^9 → ℝ} {r : ℝ}
    (hΦ : Continuous Φ) (hsupp : ∀ x : ℝ^9, r ≤ ‖x‖ → Φ x = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ^9, |Φ x| ≤ M := by
  by_cases hr : 0 ≤ r
  · obtain ⟨x₀, _, hmax⟩ := (isCompact_closedBall (0 : ℝ^9) r).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hr⟩ hΦ.abs.continuousOn
    refine ⟨|Φ x₀|, abs_nonneg _, fun x => ?_⟩
    by_cases hx : ‖x‖ ≤ r
    · exact hmax (by rwa [Metric.mem_closedBall, dist_zero_right])
    · rw [hsupp x (le_of_not_ge hx), abs_zero]; exact abs_nonneg _
  · refine ⟨0, le_rfl, fun x => ?_⟩
    rw [hsupp x (by linarith [norm_nonneg x]), abs_zero]

private lemma uniformContinuous_of_zero_outside {Φ : ℝ^9 → ℝ} {r : ℝ}
    (hΦ : Continuous Φ) (hsupp : ∀ x : ℝ^9, r ≤ ‖x‖ → Φ x = 0) :
    UniformContinuous Φ := by
  have hcs : HasCompactSupport Φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ^9) (max r 0)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    exact hx (hsupp x (le_trans (le_max_left r 0) hlt.le))
  exact hcs.uniformContinuous_of_continuous hΦ

private lemma conv9_approx {Φ : ℝ^9 → ℝ} {r ε : ℝ}
    (hΦ : Continuous Φ) (hsupp : ∀ x : ℝ^9, r ≤ ‖x‖ → Φ x = 0) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ₀ ≤ δ → ∀ x : ℝ^9, |conv9 Φ δ x - Φ x| < ε := by
  obtain ⟨M, hM_nn, hM⟩ := bounded_of_zero_outside hΦ hsupp
  have huc := uniformContinuous_of_zero_outside hΦ hsupp
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  have htend : Tendsto (fun δ : ℝ => (2 * M + 1) * (9 * Real.sqrt 2 * Real.exp (-(δ ^ 2) * (η / 3) ^ 2 / 2)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => -(δ ^ 2) * (η / 3) ^ 2 / 2) atTop atBot := by
      have hc : 0 < (η / 3) ^ 2 / 2 := by positivity
      have hsq : Tendsto (fun δ : ℝ => δ ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      have hmul := Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.atTop_mul_const hc hsq)
      refine hmul.congr fun δ => by simp only [Function.comp_apply]; ring
    have h2 : Tendsto (fun δ : ℝ => Real.exp (-(δ ^ 2) * (η / 3) ^ 2 / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using (h2.const_mul (9 * Real.sqrt 2)).const_mul (2 * M + 1)
  obtain ⟨D, hD⟩ := (Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε))
  let δ₀ : ℝ := max D 1
  refine ⟨δ₀, by positivity, fun δ hδ x => ?_⟩
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity : (0 : ℝ) < δ₀) hδ
  have hδ_ge : D ≤ δ := le_trans (le_max_left D 1) hδ
  have htail_small : (2 * M + 1) * (9 * Real.sqrt 2 * Real.exp (-(δ ^ 2) * (η / 3) ^ 2 / 2)) < ε / 2 := by
    have htmp := hD δ hδ_ge
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at htmp
    exact htmp
  have hint1 : Integrable (fun u : Fin 9 → ℝ => Φ (x - WithLp.toLp 2 u) * gauss9 δ u) := by
    refine ((integrable_gauss9 hδ_pos).const_mul M).mono' ?_ ?_
    · exact ((hΦ.comp (continuous_const.sub (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous)).mul
        (continuous_gauss9 δ)).aestronglyMeasurable
    · exact Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss9_pos hδ_pos u)]
        exact mul_le_mul_of_nonneg_right (hM _) (gauss9_pos hδ_pos u).le
  have hint2 : Integrable (fun u : Fin 9 → ℝ => Φ x * gauss9 δ u) :=
    (integrable_gauss9 hδ_pos).const_mul (Φ x)
  have hdiff : conv9 Φ δ x - Φ x = ∫ u : Fin 9 → ℝ, (Φ (x - WithLp.toLp 2 u) - Φ x) * gauss9 δ u := by
    have hΦx : Φ x = ∫ u : Fin 9 → ℝ, Φ x * gauss9 δ u := by
      rw [integral_const_mul, integral_gauss9 hδ_pos, mul_one]
    conv_lhs => rw [conv9, hΦx]
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun u => by ring)
  rw [hdiff]
  have hmeas9 : MeasurableSet {w : Fin 9 → ℝ | η ≤ ‖WithLp.toLp 2 w‖} :=
    measurableSet_le measurable_const (continuous_norm.comp (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous).measurable
  have htail_int : Integrable ({w : Fin 9 → ℝ | η ≤ ‖WithLp.toLp 2 w‖}.indicator (gauss9 δ)) :=
    (integrable_gauss9 hδ_pos).indicator hmeas9
  let gdom : (Fin 9 → ℝ) → ℝ := fun u =>
    (ε / 2) * gauss9 δ u + (2 * M + 1) * {w : Fin 9 → ℝ | η ≤ ‖WithLp.toLp 2 w‖}.indicator (gauss9 δ) u
  have hdom_int : Integrable gdom :=
    ((integrable_gauss9 hδ_pos).const_mul (ε / 2)).add (htail_int.const_mul _)
  have hpt : ∀ u : Fin 9 → ℝ, |(Φ (x - WithLp.toLp 2 u) - Φ x) * gauss9 δ u| ≤ gdom u := by
    intro u
    rw [abs_mul, abs_of_pos (gauss9_pos hδ_pos u)]
    by_cases hu : η ≤ ‖WithLp.toLp 2 u‖
    · dsimp [gdom]; rw [Set.indicator_of_mem (show u ∈ {w : Fin 9 → ℝ | η ≤ ‖WithLp.toLp 2 w‖} from hu)]
      have hbd : |Φ (x - WithLp.toLp 2 u) - Φ x| ≤ 2 * M := by
        have := abs_sub (Φ (x - WithLp.toLp 2 u)) (Φ x)
        linarith [hM (x - WithLp.toLp 2 u), hM x]
      have hg := (gauss9_pos hδ_pos u).le
      nlinarith
    · dsimp [gdom]; rw [Set.indicator_of_notMem (show u ∉ {w : Fin 9 → ℝ | η ≤ ‖WithLp.toLp 2 w‖} from hu), mul_zero, add_zero]
      have hlt : dist (x - WithLp.toLp 2 u) x < η := by
        rw [dist_eq_norm]
        have : x - WithLp.toLp 2 u - x = -WithLp.toLp 2 u := by abel
        rw [this, norm_neg]
        exact lt_of_not_ge hu
      have hsmall : |Φ (x - WithLp.toLp 2 u) - Φ x| < ε / 2 := by
        simpa [Real.dist_eq] using hη hlt
      exact mul_le_mul_of_nonneg_right hsmall.le (gauss9_pos hδ_pos u).le
  have hnorm_le : |∫ u : Fin 9 → ℝ, (Φ (x - WithLp.toLp 2 u) - Φ x) * gauss9 δ u| ≤
      ∫ u : Fin 9 → ℝ, |(Φ (x - WithLp.toLp 2 u) - Φ x) * gauss9 δ u| :=
    abs_integral_le_integral_abs
  have hint_abs : Integrable (fun u : Fin 9 → ℝ => |(Φ (x - WithLp.toLp 2 u) - Φ x) * gauss9 δ u|) :=
    (hint1.sub hint2).abs.congr (Eventually.of_forall fun u => by dsimp only [Pi.sub_apply]; congr 1; ring)
  have hle_dom : ∫ u : Fin 9 → ℝ, |(Φ (x - WithLp.toLp 2 u) - Φ x) * gauss9 δ u| ≤ ∫ u : Fin 9 → ℝ, gdom u :=
    integral_mono hint_abs hdom_int hpt
  have hdom_eval : ∫ u : Fin 9 → ℝ, gdom u ≤
      ε / 2 + (2 * M + 1) * (9 * Real.sqrt 2 * Real.exp (-(δ ^ 2) * (η / 3) ^ 2 / 2)) := by
    dsimp [gdom]
    rw [integral_add ((integrable_gauss9 hδ_pos).const_mul (ε / 2)) (htail_int.const_mul _),
      integral_const_mul, integral_gauss9 hδ_pos, mul_one, integral_const_mul]
    have hgt := gauss9_tail hδ_pos hη_pos
    have hpos_c : 0 ≤ 2 * M + 1 := by linarith
    nlinarith
  linarith

private lemma pderivE_conv9 {Φ : ℝ^9 → ℝ} {r δ : ℝ} (hδ : 0 < δ)
    (hΦ : ContDiff ℝ 1 Φ) (hsupp : ∀ x : ℝ^9, r ≤ ‖x‖ → Φ x = 0) (i : Fin 9) (x : ℝ^9) :
    pderivE i (conv9 Φ δ) x = conv9 (pderivE i Φ) δ x := by
  have hMΦ : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ^9, |Φ y| ≤ M :=
    bounded_of_zero_outside hΦ.continuous hsupp
  obtain ⟨M, _, hM⟩ := hMΦ
  have hsupp_fderiv : ∀ y : ℝ^9, max r 0 + 1 ≤ ‖y‖ → fderiv ℝ Φ y = 0 := by
    intro y hy
    have hev : Φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {z : ℝ^9 | max r 0 < ‖z‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (by linarith : max r 0 < ‖y‖)] with z hz
      exact hsupp z (le_trans (le_max_left r 0) hz.le)
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hM' : ∃ M' : ℝ, 0 ≤ M' ∧ ∀ y : ℝ^9, ‖fderiv ℝ Φ y‖ ≤ M' := by
    have hcont : Continuous (fun y : ℝ^9 => ‖fderiv ℝ Φ y‖) :=
      (hΦ.continuous_fderiv one_ne_zero).norm
    obtain ⟨y₀, _, hmax⟩ := (isCompact_closedBall (0 : ℝ^9) (max r 0 + 1)).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hcont.continuousOn
    refine ⟨‖fderiv ℝ Φ y₀‖, norm_nonneg _, fun y => ?_⟩
    by_cases hy : ‖y‖ ≤ max r 0 + 1
    · exact hmax (by rwa [Metric.mem_closedBall, dist_zero_right])
    · rw [hsupp_fderiv y (le_of_not_ge hy), norm_zero]; exact norm_nonneg _
  obtain ⟨M', hM'_nn, hM'⟩ := hM'
  let F : ℝ^9 → (Fin 9 → ℝ) → ℝ := fun z u => Φ (z - WithLp.toLp 2 u) * gauss9 δ u
  let F' : ℝ^9 → (Fin 9 → ℝ) → (ℝ^9 →L[ℝ] ℝ) := fun z u =>
    gauss9 δ u • fderiv ℝ Φ (z - WithLp.toLp 2 u)
  have hfd : HasFDerivAt (fun z => ∫ u : Fin 9 → ℝ, F z u) (∫ u : Fin 9 → ℝ, F' x u) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun u : Fin 9 → ℝ => M' * gauss9 δ u) (s := Set.univ) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun z =>
        ((hΦ.continuous.comp (continuous_const.sub (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous)).mul
          (continuous_gauss9 δ)).aestronglyMeasurable
    · refine ((integrable_gauss9 hδ).const_mul M).mono' ?_ ?_
      · exact ((hΦ.continuous.comp (continuous_const.sub (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous)).mul
          (continuous_gauss9 δ)).aestronglyMeasurable
      · exact Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss9_pos hδ u)]
          exact mul_le_mul_of_nonneg_right (hM _) (gauss9_pos hδ u).le
    · exact ((continuous_gauss9 δ).smul ((hΦ.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous))).aestronglyMeasurable
    · exact Eventually.of_forall fun u z _ => by
        dsimp [F']
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (gauss9_pos hδ u), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM' _) (gauss9_pos hδ u).le
    · exact (integrable_gauss9 hδ).const_mul M'
    · exact Eventually.of_forall fun u z _ => by
        have h1 : HasFDerivAt (fun w : ℝ^9 => Φ (w - WithLp.toLp 2 u))
            (fderiv ℝ Φ (z - WithLp.toLp 2 u)) z := by
          have hsub : HasFDerivAt (fun w : ℝ^9 => w - WithLp.toLp 2 u) (ContinuousLinearMap.id ℝ (ℝ^9)) z :=
            (hasFDerivAt_id z).sub_const _
          have hcomp := ((hΦ.differentiable one_ne_zero).differentiableAt (x := z - WithLp.toLp 2 u)).hasFDerivAt.comp z hsub
          rw [ContinuousLinearMap.comp_id] at hcomp
          exact hcomp
        have h2 := h1.mul_const (gauss9 δ u)
        exact h2
  have hF'_int : Integrable (F' x) := by
    refine ((integrable_gauss9 hδ).const_mul M').mono' ?_ ?_
    · exact ((continuous_gauss9 δ).smul ((hΦ.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous))).aestronglyMeasurable
    · exact Eventually.of_forall fun u => by
        dsimp [F']
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (gauss9_pos hδ u), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM' _) (gauss9_pos hδ u).le
  change fderiv ℝ (fun z => ∫ u : Fin 9 → ℝ, F z u) x (eBasis i) = _
  rw [hfd.fderiv, ContinuousLinearMap.integral_apply hF'_int]
  dsimp [conv9, pderivE, F']
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp [smul_eq_mul, mul_comm]

private lemma conv9_eq_kernel_integral (Φ : ℝ^9 → ℝ) (δ : ℝ) (x : ℝ^9) :
    conv9 Φ δ x = ∫ y : Fin 9 → ℝ, Φ (WithLp.toLp 2 y) * gauss9 δ (fun i => x i - y i) := by
  unfold conv9
  have h := MeasureTheory.integral_sub_left_eq_self
    (fun y : Fin 9 → ℝ => Φ (WithLp.toLp 2 y) * gauss9 δ (fun i => x i - y i))
    (volume : Measure (Fin 9 → ℝ)) (fun i => x i)
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  have hsub : WithLp.toLp 2 ((fun i => x i) - u) = x - WithLp.toLp 2 u := by
    ext i; rfl
  have harg : (fun i : Fin 9 => x i - ((fun j => x j) - u) i) = u := by
    ext i; simp
  rw [hsub, harg]

private noncomputable def taylorExp (M : ℕ) (s : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (M + 1), s ^ m / (m.factorial : ℝ)

private lemma hasDerivAt_taylorExp (M : ℕ) (s : ℝ) :
    HasDerivAt (taylorExp (M + 1)) (taylorExp M s) s := by
  unfold taylorExp
  have h1 : HasDerivAt (fun t : ℝ => ∑ m ∈ Finset.range (M + 2), t ^ m / (m.factorial : ℝ))
      (∑ m ∈ Finset.range (M + 2), match m with
        | 0 => 0
        | k + 1 => ((k + 1 : ℕ) : ℝ) * s ^ k / ((k + 1).factorial : ℝ)) s := by
    refine HasDerivAt.fun_sum fun m _ => ?_
    cases m with
    | zero => simpa using hasDerivAt_const s (1 : ℝ)
    | succ k =>
      have hp := (hasDerivAt_pow (k + 1) s).div_const ((k + 1).factorial : ℝ)
      simpa using hp
  have hsum : (∑ m ∈ Finset.range (M + 2), match m with
        | 0 => 0
        | k + 1 => ((k + 1 : ℕ) : ℝ) * s ^ k / ((k + 1).factorial : ℝ)) =
      ∑ m ∈ Finset.range (M + 1), s ^ m / (m.factorial : ℝ) := by
    rw [Finset.sum_range_succ']
    simp only [add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hk]
  rwa [hsum] at h1

private lemma contDiff_taylorExp (M : ℕ) : ContDiff ℝ ∞ (taylorExp M) := by
  unfold taylorExp
  exact ContDiff.sum fun m _ => (contDiff_id.pow m).div_const _

private lemma deriv_taylorExp (M : ℕ) : deriv (taylorExp (M + 1)) = taylorExp M := by
  funext s; exact (hasDerivAt_taylorExp M s).deriv

private lemma taylorExp_approx {B η : ℝ} (_hB : 0 ≤ B) (hη : 0 < η) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ s : ℝ, |s| ≤ B →
      |Real.exp s - taylorExp M s| < η ∧
      |Real.exp s - taylorExp (M - 1) s| < η ∧
      |Real.exp s - taylorExp (M - 2) s| < η := by
  have hsumB : Summable (fun m : ℕ => B ^ m / (m.factorial : ℝ)) :=
    Real.summable_pow_div_factorial B
  have htend : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, B ^ m / (m.factorial : ℝ))
      atTop (𝓝 (∑' m : ℕ, B ^ m / (m.factorial : ℝ))) :=
    hsumB.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend η hη
  refine ⟨N + 2, by omega, fun s hs => ?_⟩
  have hbound_k : ∀ K : ℕ, N ≤ K → |Real.exp s - taylorExp K s| < η := by
    intro K hK
    have hexp : Real.exp s = ∑' m : ℕ, s ^ m / (m.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ]
      exact congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) s
    have hsumS : Summable (fun m : ℕ => s ^ m / (m.factorial : ℝ)) := by
      refine Summable.of_norm_bounded hsumB fun m => ?_
      rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
      gcongr
    have htail : Real.exp s - taylorExp K s = ∑' m : ℕ, s ^ (m + (K + 1)) / ((m + (K + 1)).factorial : ℝ) := by
      rw [hexp, taylorExp]
      exact (eq_sub_of_add_eq' (hsumS.sum_add_tsum_nat_add (K + 1))).symm
    have htail_B : (∑' m : ℕ, B ^ m / (m.factorial : ℝ)) - ∑ m ∈ Finset.range (K + 1), B ^ m / (m.factorial : ℝ) =
        ∑' m : ℕ, B ^ (m + (K + 1)) / ((m + (K + 1)).factorial : ℝ) :=
      (eq_sub_of_add_eq' (hsumB.sum_add_tsum_nat_add (K + 1))).symm
    have hle : |Real.exp s - taylorExp K s| ≤
        ∑' m : ℕ, B ^ (m + (K + 1)) / ((m + (K + 1)).factorial : ℝ) := by
      rw [htail, ← Real.norm_eq_abs]
      have hs' : Summable (fun m : ℕ => s ^ (m + (K + 1)) / ((m + (K + 1)).factorial : ℝ)) :=
        (summable_nat_add_iff (f := fun m : ℕ => s ^ m / (m.factorial : ℝ)) (K + 1)).mpr hsumS
      have hB' : Summable (fun m : ℕ => B ^ (m + (K + 1)) / ((m + (K + 1)).factorial : ℝ)) :=
        (summable_nat_add_iff (f := fun m : ℕ => B ^ m / (m.factorial : ℝ)) (K + 1)).mpr hsumB
      refine (norm_tsum_le_tsum_norm hs'.norm).trans (hs'.norm.tsum_le_tsum (fun m => ?_) hB')
      rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
      gcongr
    have hsmall : ∑' m : ℕ, B ^ (m + (K + 1)) / ((m + (K + 1)).factorial : ℝ) < η := by
      rw [← htail_B]
      have hdist := hN (K + 1) (by omega)
      rw [Real.dist_eq, abs_sub_comm] at hdist
      exact lt_of_le_of_lt (le_abs_self _) hdist
    exact lt_of_le_of_lt hle hsmall
  exact ⟨hbound_k (N + 2) (by omega), hbound_k (N + 1) (by omega), hbound_k N (by omega)⟩

private noncomputable def kernelEval (c δ : ℝ) (φ : ℝ → ℝ) (x : ℝ^9) (y : Fin 9 → ℝ) : ℝ :=
  c * φ (-(δ ^ 2) * ∑ i : Fin 9, (x i - y i) ^ 2)

private lemma norm_pi_le_toLp (y : Fin 9 → ℝ) : ‖y‖ ≤ ‖WithLp.toLp 2 y‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro m
  exact PiLp.norm_apply_le (p := (2 : ENNReal)) (WithLp.toLp 2 y) m

private lemma clm_eq_sum_eBasis (L : ℝ^9 →L[ℝ] ℝ) :
    L = ∑ m : Fin 9, (L (eBasis m)) • coordCLM m := by
  ext v
  have hv : v = ∑ m : Fin 9, v m • eBasis m := by ext k; simp [eBasis, EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, coordCLM, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ => by
    change v m * L (eBasis m) = L (eBasis m) * v m; ring

private lemma pderivE_kernelEval {c δ : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (i : Fin 9) (x : ℝ^9) (y : Fin 9 → ℝ) :
    pderivE i (fun z : ℝ^9 => kernelEval c δ φ z y) x =
      c * (-(2 * δ ^ 2 * (x i - y i))) * deriv φ (-(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2) := by
  let q : ℝ^9 → ℝ := fun z => -(δ ^ 2) * ∑ m : Fin 9, (z m - y m) ^ 2
  have hcoord : ∀ m : Fin 9, DifferentiableAt ℝ (fun z : ℝ^9 => z m) x := fun m => (coordCLM m).differentiableAt
  have hq_diff : DifferentiableAt ℝ q x := by
    refine (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun m _ => ?_)
    exact ((hcoord m).sub (differentiableAt_const (y m))).pow 2
  have hq_pd : pderivE i q x = -(2 * δ ^ 2 * (x i - y i)) := by
    have hsum : q = fun z => -(δ ^ 2) * ∑ m : Fin 9, (z m - y m) * (z m - y m) := by
      funext z; dsimp [q]; congr 1; refine Finset.sum_congr rfl fun m _ => sq _
    have hdsum : DifferentiableAt ℝ (fun z : ℝ^9 => ∑ m : Fin 9, (z m - y m) * (z m - y m)) x :=
      DifferentiableAt.fun_sum fun m _ =>
        ((hcoord m).sub (differentiableAt_const (y m))).mul ((hcoord m).sub (differentiableAt_const (y m)))
    rw [hsum, pderivE_smul _ hdsum, pderivE_sum]
    · have hterm : ∀ m : Fin 9, pderivE i (fun z : ℝ^9 => (z m - y m) * (z m - y m)) x =
          if m = i then 2 * (x i - y i) else 0 := by
        intro m
        have hdm : DifferentiableAt ℝ (fun z : ℝ^9 => z m - y m) x :=
          (hcoord m).sub (differentiableAt_const (y m))
        rw [pderivE_mul hdm hdm, pderivE_sub (hcoord m) (differentiableAt_const _),
          pderivE_coord, pderivE_const]
        split_ifs with h
        · subst h; ring
        · ring
      simp [hterm]; ring
    · intro m _
      have hdm : DifferentiableAt ℝ (fun z : ℝ^9 => z m - y m) x :=
        (hcoord m).sub (differentiableAt_const (y m))
      exact hdm.mul hdm
  have hφd : DifferentiableAt ℝ φ (q x) := (hφ.differentiable (by norm_num)).differentiableAt
  have hcomp : HasFDerivAt (fun z : ℝ^9 => φ (q z))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ (q x))).comp (fderiv ℝ q x)) x :=
    hφd.hasDerivAt.hasFDerivAt.comp x hq_diff.hasFDerivAt
  have hke : (fun z : ℝ^9 => kernelEval c δ φ z y) = fun z => c * φ (q z) := rfl
  rw [hke, pderivE_smul c hcomp.differentiableAt]
  have hval : pderivE i (fun z : ℝ^9 => φ (q z)) x = deriv φ (q x) * pderivE i q x := by
    simp only [pderivE, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
    ring
  rw [hval, hq_pd]
  ring

private lemma pderivE2_kernelEval {c δ : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (i j : Fin 9) (x : ℝ^9) (y : Fin 9 → ℝ) :
    pderivE j (pderivE i (fun z : ℝ^9 => kernelEval c δ φ z y)) x =
      c * ((if i = j then -(2 * δ ^ 2) else 0) * deriv φ (-(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2) +
        4 * δ ^ 4 * (x i - y i) * (x j - y j) * deriv (deriv φ) (-(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2)) := by
  have h1 : pderivE i (fun z : ℝ^9 => kernelEval c δ φ z y) =
      fun z => (-(2 * c * δ ^ 2) * (z i - y i)) *
        deriv φ (-(δ ^ 2) * ∑ m : Fin 9, (z m - y m) ^ 2) := by
    funext z; rw [pderivE_kernelEval hφ]; ring
  rw [h1]
  have hφ' : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (hφ.of_le (by norm_num : ((1 : ℕ) + 1 : WithTop ℕ∞) ≤ 2))).2.2
  let q : ℝ^9 → ℝ := fun z => -(δ ^ 2) * ∑ m : Fin 9, (z m - y m) ^ 2
  have hq_cd : ContDiff ℝ 1 q :=
    contDiff_const.mul (ContDiff.sum fun m _ => ((coordCLM m).contDiff.sub contDiff_const).pow 2)
  have hci : DifferentiableAt ℝ (fun z : ℝ^9 => z i) x := (coordCLM i).differentiableAt
  have hda : DifferentiableAt ℝ (fun z : ℝ^9 => -(2 * c * δ ^ 2) * (z i - y i)) x :=
    (differentiableAt_const _).mul (hci.sub (differentiableAt_const _))
  have hdb : DifferentiableAt ℝ (fun z : ℝ^9 => deriv φ (q z)) x :=
    ((hφ'.comp hq_cd).differentiable one_ne_zero).differentiableAt
  rw [pderivE_mul hda hdb]
  have hpa : pderivE j (fun z : ℝ^9 => -(2 * c * δ ^ 2) * (z i - y i)) x =
      if i = j then -(2 * c * δ ^ 2) else 0 := by
    have hdiff_sub : DifferentiableAt ℝ (fun z : ℝ^9 => z i - y i) x := hci.sub (differentiableAt_const _)
    rw [pderivE_smul (-(2 * c * δ ^ 2)) hdiff_sub,
      pderivE_sub hci (differentiableAt_const _),
      pderivE_coord, pderivE_const]
    split_ifs <;> ring
  have hpb : pderivE j (fun z : ℝ^9 => deriv φ (q z)) x =
      -(2 * δ ^ 2 * (x j - y j)) * deriv (deriv φ) (q x) := by
    have hq_pd : pderivE j q x = -(2 * δ ^ 2 * (x j - y j)) := by
      have hke := pderivE_kernelEval (c := 1) (δ := δ) (φ := fun t => t) contDiff_id j x y
      have heq : (fun z : ℝ^9 => kernelEval 1 δ (fun t => t) z y) = q := by
        funext z; simp [kernelEval, q]
      rw [heq] at hke
      simpa using hke
    have hφ'd : DifferentiableAt ℝ (deriv φ) (q x) :=
      (hφ'.differentiable one_ne_zero).differentiableAt
    have hcomp : HasFDerivAt (fun z : ℝ^9 => deriv φ (q z))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (deriv φ) (q x))).comp (fderiv ℝ q x)) x :=
      hφ'd.hasDerivAt.hasFDerivAt.comp x ((hq_cd.differentiable one_ne_zero).differentiableAt.hasFDerivAt)
    have hval : pderivE j (fun z : ℝ^9 => deriv φ (q z)) x = deriv (deriv φ) (q x) * pderivE j q x := by
      simp only [pderivE, hcomp.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
      ring
    rw [hval, hq_pd]
    ring
  rw [hpa, hpb]
  split_ifs <;> dsimp [q] <;> ring

private lemma exists_bound_on_compact_prod {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {K₁ : Set α} {K₂ : Set β} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {g : α → β → ℝ} (hg : Continuous (fun p : α × β => g p.1 p.2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ K₁, ∀ b ∈ K₂, g a b ≤ B := by
  by_cases hne : (K₁ ×ˢ K₂).Nonempty
  · obtain ⟨p₀, _, hmax⟩ := (hK₁.prod hK₂).exists_isMaxOn hne hg.continuousOn
    refine ⟨max (g p₀.1 p₀.2) 0, le_max_right _ _, fun a ha b hb => ?_⟩
    exact (hmax (show (a, b) ∈ K₁ ×ˢ K₂ from ⟨ha, hb⟩)).trans (le_max_left _ _)
  · refine ⟨0, le_rfl, fun a ha b hb => False.elim (hne ⟨(a, b), ha, hb⟩)⟩

private lemma continuous_fderiv_kernelEval {c δ : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (fun p : ℝ^9 × (Fin 9 → ℝ) => fderiv ℝ (fun w => kernelEval c δ φ w p.2) p.1) := by
  have heq : (fun p : ℝ^9 × (Fin 9 → ℝ) => fderiv ℝ (fun w => kernelEval c δ φ w p.2) p.1) =
      fun p => ∑ m : Fin 9, (c * (-(2 * δ ^ 2 * (p.1 m - p.2 m))) *
        deriv φ (-(δ ^ 2) * ∑ k : Fin 9, (p.1 k - p.2 k) ^ 2)) • coordCLM m := by
    funext p
    rw [clm_eq_sum_eBasis (fderiv ℝ (fun w => kernelEval c δ φ w p.2) p.1)]
    refine Finset.sum_congr rfl fun m _ => by rw [← pderivE_kernelEval hφ]; rfl
  rw [heq]
  have hφ'_cont : Continuous (deriv φ) :=
    ((contDiff_succ_iff_deriv.mp (hφ.of_le (by norm_num : ((1 : ℕ) + 1 : WithTop ℕ∞) ≤ 2))).2.2).continuous
  refine continuous_finsetSum Finset.univ fun m _ => ?_
  have hcoef : Continuous (fun p : ℝ^9 × (Fin 9 → ℝ) =>
      c * (-(2 * δ ^ 2 * (p.1 m - p.2 m))) *
        deriv φ (-(δ ^ 2) * ∑ k : Fin 9, (p.1 k - p.2 k) ^ 2)) :=
    (continuous_const.mul ((continuous_const.mul
      (((coordCLM m).continuous.comp continuous_fst).sub ((continuous_apply m).comp continuous_snd))).neg)).mul
      (hφ'_cont.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun k _ =>
        (((coordCLM k).continuous.comp continuous_fst).sub ((continuous_apply k).comp continuous_snd)).pow 2)))
  exact hcoef.smul continuous_const

private lemma pderivE_general_kernel_integral {G : ℝ^9 → ℝ} {r : ℝ}
    (hG_cont : Continuous G) (hG_supp : ∀ z : ℝ^9, r ≤ ‖z‖ → G z = 0)
    (K : ℝ^9 → (Fin 9 → ℝ) → ℝ)
    (hK_snd : ∀ z : ℝ^9, Continuous (fun y : Fin 9 → ℝ => K z y))
    (hK_diff : ∀ y : Fin 9 → ℝ, ∀ z : ℝ^9, DifferentiableAt ℝ (fun w => K w y) z)
    (hK_fderiv : Continuous (fun p : ℝ^9 × (Fin 9 → ℝ) => fderiv ℝ (fun w => K w p.2) p.1))
    (j : Fin 9) (x : ℝ^9) :
    pderivE j (fun z : ℝ^9 => ∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * K z y) x =
      ∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * pderivE j (fun z : ℝ^9 => K z y) x := by
  let R₀ : ℝ := max r 0 + 1
  let Kset : Set (Fin 9 → ℝ) := Metric.closedBall 0 R₀
  have hK_comp : IsCompact Kset := isCompact_closedBall 0 R₀
  have hK_meas : MeasurableSet Kset := isClosed_closedBall.measurableSet
  have hG_out : ∀ y : Fin 9 → ℝ, y ∉ Kset → G (WithLp.toLp 2 y) = 0 := by
    intro y hy
    apply hG_supp
    have hnorm_le : ‖y‖ ≤ ‖WithLp.toLp 2 y‖ := norm_pi_le_toLp y
    have hlt : R₀ < ‖y‖ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      exact lt_of_not_ge hy
    linarith [le_max_left r 0]
  let F : ℝ^9 → (Fin 9 → ℝ) → ℝ := fun z y => G (WithLp.toLp 2 y) * K z y
  let F' : ℝ^9 → (Fin 9 → ℝ) → (ℝ^9 →L[ℝ] ℝ) := fun z y =>
    G (WithLp.toLp 2 y) • fderiv ℝ (fun w => K w y) z
  obtain ⟨M, hM_nn, hM⟩ := bounded_of_zero_outside hG_cont hG_supp
  obtain ⟨C, _, hC_bd⟩ := exists_bound_on_compact_prod
    (g := fun (z : ℝ^9) (y : Fin 9 → ℝ) => ‖fderiv ℝ (fun w => K w y) z‖)
    (isCompact_closedBall x 1) hK_comp hK_fderiv.norm
  let bound : (Fin 9 → ℝ) → ℝ := Kset.indicator (fun _ => M * C)
  have hbound_int : Integrable bound :=
    (continuousOn_const (c := M * C)).integrableOn_compact hK_comp |>.integrable_indicator hK_meas
  have hF_cont : ∀ z : ℝ^9, Continuous (F z) := fun z =>
    (hG_cont.comp (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous).mul (hK_snd z)
  have hF_int : Integrable (F x) := by
    have h1 : IntegrableOn (F x) Kset := (hF_cont x).continuousOn.integrableOn_compact hK_comp
    have heq : F x = Kset.indicator (F x) := by
      funext y; by_cases hy : y ∈ Kset
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy, F, hG_out y hy]
    rw [heq]; exact h1.integrable_indicator hK_meas
  have hF'_cont : Continuous (F' x) :=
    (hG_cont.comp (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous).smul
      (hK_fderiv.comp (continuous_const.prodMk continuous_id))
  have hF'_bound : ∀ y : Fin 9 → ℝ, ∀ z ∈ Metric.closedBall x 1, ‖F' z y‖ ≤ bound y := by
    intro y z hz
    by_cases hy : y ∈ Kset
    · simp only [bound, Set.indicator_of_mem hy, F', norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hM _) (hC_bd z hz y hy) (norm_nonneg _) hM_nn
    · simp only [bound, Set.indicator_of_notMem hy, F', hG_out y hy, zero_smul, norm_zero, le_rfl]
  have hfd : HasFDerivAt (fun z => ∫ y : Fin 9 → ℝ, F z y) (∫ y : Fin 9 → ℝ, F' x y) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := Metric.closedBall x 1) (Metric.closedBall_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun z => (hF_cont z).aestronglyMeasurable)
      hF_int hF'_cont.aestronglyMeasurable
      (Eventually.of_forall hF'_bound) hbound_int
      (Eventually.of_forall fun y z _ => (hK_diff y z).hasFDerivAt.const_mul (G (WithLp.toLp 2 y)))
  have hF'_int : Integrable (F' x) :=
    hbound_int.mono' hF'_cont.aestronglyMeasurable
      (Eventually.of_forall fun y => hF'_bound y x (Metric.mem_closedBall_self zero_le_one))
  change fderiv ℝ (fun z => ∫ y : Fin 9 → ℝ, F z y) x (eBasis j) = _
  rw [hfd.fderiv, ContinuousLinearMap.integral_apply hF'_int]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [F', pderivE, smul_eq_mul]

private lemma pderivE_kernel_integral {G : ℝ^9 → ℝ} {r c δ : ℝ} {φ : ℝ → ℝ}
    (hG_cont : Continuous G) (hG_supp : ∀ z : ℝ^9, r ≤ ‖z‖ → G z = 0)
    (hφ : ContDiff ℝ 2 φ) (i : Fin 9) (x : ℝ^9) :
    pderivE i (fun z : ℝ^9 => ∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * kernelEval c δ φ z y) x =
      ∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * pderivE i (fun z : ℝ^9 => kernelEval c δ φ z y) x :=
  pderivE_general_kernel_integral hG_cont hG_supp (fun z y => kernelEval c δ φ z y)
    (fun z => continuous_const.mul (hφ.continuous.comp (continuous_const.mul
      (continuous_finsetSum Finset.univ fun m _ => (continuous_const.sub (continuous_apply m)).pow 2))))
    (fun y z =>
      ((contDiff_const.mul (hφ.comp (contDiff_const.mul
        (ContDiff.sum fun m _ => ((coordCLM m).contDiff.sub contDiff_const).pow 2)))).differentiable
          (by norm_num)).differentiableAt (x := z))
    (continuous_fderiv_kernelEval hφ) i x

private lemma continuous_fderiv_pderivE_kernelEval {c δ : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (i : Fin 9) :
    Continuous (fun p : ℝ^9 × (Fin 9 → ℝ) =>
      fderiv ℝ (fun w => pderivE i (fun u => kernelEval c δ φ u p.2) w) p.1) := by
  have hφ' : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (hφ.of_le (by norm_num : ((1 : ℕ) + 1 : WithTop ℕ∞) ≤ 2))).2.2
  have hφ''_cont : Continuous (deriv (deriv φ)) := (contDiff_one_iff_deriv.mp hφ').2
  have heq : (fun p : ℝ^9 × (Fin 9 → ℝ) =>
        fderiv ℝ (fun w => pderivE i (fun u => kernelEval c δ φ u p.2) w) p.1) =
      fun p => ∑ m : Fin 9, (c * ((if i = m then -(2 * δ ^ 2) else 0) *
          deriv φ (-(δ ^ 2) * ∑ k : Fin 9, (p.1 k - p.2 k) ^ 2) +
        4 * δ ^ 4 * (p.1 i - p.2 i) * (p.1 m - p.2 m) *
          deriv (deriv φ) (-(δ ^ 2) * ∑ k : Fin 9, (p.1 k - p.2 k) ^ 2))) • coordCLM m := by
    funext p
    rw [clm_eq_sum_eBasis (fderiv ℝ (fun w => pderivE i (fun u => kernelEval c δ φ u p.2) w) p.1)]
    refine Finset.sum_congr rfl fun m _ => by rw [← pderivE2_kernelEval hφ]; rfl
  rw [heq]
  have hq_cont : Continuous (fun p : ℝ^9 × (Fin 9 → ℝ) => -(δ ^ 2) * ∑ k : Fin 9, (p.1 k - p.2 k) ^ 2) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun k _ =>
      (((coordCLM k).continuous.comp continuous_fst).sub ((continuous_apply k).comp continuous_snd)).pow 2)
  refine continuous_finsetSum Finset.univ fun m _ => ?_
  have hcoef : Continuous (fun p : ℝ^9 × (Fin 9 → ℝ) =>
      c * ((if i = m then -(2 * δ ^ 2) else 0) *
          deriv φ (-(δ ^ 2) * ∑ k : Fin 9, (p.1 k - p.2 k) ^ 2) +
        4 * δ ^ 4 * (p.1 i - p.2 i) * (p.1 m - p.2 m) *
          deriv (deriv φ) (-(δ ^ 2) * ∑ k : Fin 9, (p.1 k - p.2 k) ^ 2))) :=
    continuous_const.mul ((continuous_const.mul (hφ'.continuous.comp hq_cont)).add
      (((continuous_const.mul (((coordCLM i).continuous.comp continuous_fst).sub
        ((continuous_apply i).comp continuous_snd))).mul
        (((coordCLM m).continuous.comp continuous_fst).sub
          ((continuous_apply m).comp continuous_snd))).mul (hφ''_cont.comp hq_cont)))
  exact hcoef.smul continuous_const

private lemma continuous_pderivE_kernelEval_snd {c δ : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (i : Fin 9) (z : ℝ^9) :
    Continuous (fun y : Fin 9 → ℝ => pderivE i (fun w => kernelEval c δ φ w y) z) := by
  have hφ' : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (hφ.of_le (by norm_num : ((1 : ℕ) + 1 : WithTop ℕ∞) ≤ 2))).2.2
  have heq : (fun y : Fin 9 → ℝ => pderivE i (fun w => kernelEval c δ φ w y) z) =
      fun y => c * (-(2 * δ ^ 2 * (z i - y i))) * deriv φ (-(δ ^ 2) * ∑ m : Fin 9, (z m - y m) ^ 2) :=
    funext fun y => pderivE_kernelEval hφ i z y
  rw [heq]
  exact (continuous_const.mul ((continuous_const.mul (continuous_const.sub (continuous_apply i))).neg)).mul
    (hφ'.continuous.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun m _ =>
      (continuous_const.sub (continuous_apply m)).pow 2)))

private lemma contDiff_pderivE_kernelEval_fst {c δ : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (i : Fin 9) (y : Fin 9 → ℝ) :
    ContDiff ℝ 1 (fun w : ℝ^9 => pderivE i (fun u => kernelEval c δ φ u y) w) := by
  have hφ' : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (hφ.of_le (by norm_num : ((1 : ℕ) + 1 : WithTop ℕ∞) ≤ 2))).2.2
  have heq : (fun w : ℝ^9 => pderivE i (fun u => kernelEval c δ φ u y) w) =
      fun w => c * (-(2 * δ ^ 2 * (w i - y i))) * deriv φ (-(δ ^ 2) * ∑ m : Fin 9, (w m - y m) ^ 2) :=
    funext fun w => pderivE_kernelEval hφ i w y
  rw [heq]
  exact (contDiff_const.mul ((contDiff_const.mul ((coordCLM i).contDiff.sub contDiff_const)).neg)).mul
    (hφ'.comp (contDiff_const.mul (ContDiff.sum fun m _ =>
      ((coordCLM m).contDiff.sub contDiff_const).pow 2)))

private lemma pderivE2_kernel_integral {G : ℝ^9 → ℝ} {r c δ : ℝ} {φ : ℝ → ℝ}
    (hG_cont : Continuous G) (hG_supp : ∀ z : ℝ^9, r ≤ ‖z‖ → G z = 0)
    (hφ : ContDiff ℝ 2 φ) (i j : Fin 9) (x : ℝ^9) :
    pderivE j (pderivE i (fun z : ℝ^9 => ∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * kernelEval c δ φ z y)) x =
      ∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * pderivE j (pderivE i (fun z : ℝ^9 => kernelEval c δ φ z y)) x := by
  have heq1 : pderivE i (fun z : ℝ^9 => ∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * kernelEval c δ φ z y) =
      fun z => ∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * pderivE i (fun w => kernelEval c δ φ w y) z :=
    funext fun z => pderivE_kernel_integral hG_cont hG_supp hφ i z
  rw [heq1]
  exact pderivE_general_kernel_integral hG_cont hG_supp
    (fun z y => pderivE i (fun w => kernelEval c δ φ w y) z)
    (continuous_pderivE_kernelEval_snd hφ i)
    (fun y z => ((contDiff_pderivE_kernelEval_fst hφ i y).differentiable one_ne_zero).differentiableAt)
    (continuous_fderiv_pderivE_kernelEval hφ i) j x

private noncomputable def polyKer (c δ : ℝ) (M : ℕ) (y : Fin 9 → ℝ) : MvPolynomial (Fin 9) ℝ :=
  ∑ m ∈ Finset.range (M + 1),
    MvPolynomial.C (c * (-(δ ^ 2)) ^ m / (m.factorial : ℝ)) *
      (∑ i : Fin 9, (MvPolynomial.X i - MvPolynomial.C (y i)) ^ 2) ^ m

private lemma evalE_polyKer (c δ : ℝ) (M : ℕ) (y : Fin 9 → ℝ) (x : ℝ^9) :
    evalE (polyKer c δ M y) x = kernelEval c δ (taylorExp M) x y := by
  unfold evalE polyKer kernelEval taylorExp
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_mul, MvPolynomial.eval_C, map_pow, map_sum, map_sub, MvPolynomial.eval_X]
  rw [mul_pow]
  ring

private lemma polyKer_totalDegree_le (c δ : ℝ) (M : ℕ) (y : Fin 9 → ℝ) :
    (polyKer c δ M y).totalDegree ≤ 2 * M := by
  unfold polyKer
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_pow _ m).trans ?_
  have hsq : (∑ i : Fin 9, (MvPolynomial.X i - MvPolynomial.C (y i)) ^ 2).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
    have h1 : (MvPolynomial.X i - MvPolynomial.C (y i) : MvPolynomial (Fin 9) ℝ).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_X i).le
      · rw [MvPolynomial.totalDegree_C]; omega
    omega
  nlinarith

private lemma continuous_coeff_polyKer (c δ : ℝ) (M : ℕ) (α : Fin 9 →₀ ℕ) :
    Continuous (fun y : Fin 9 → ℝ => MvPolynomial.coeff α (polyKer c δ M y)) := by
  have hpoly_coeff : ∀ P : (Fin 9 → ℝ) → MvPolynomial (Fin 9) ℝ,
      (∀ β, Continuous (fun y => MvPolynomial.coeff β (P y))) →
      ∀ Q : (Fin 9 → ℝ) → MvPolynomial (Fin 9) ℝ,
      (∀ β, Continuous (fun y => MvPolynomial.coeff β (Q y))) →
      ∀ β, Continuous (fun y => MvPolynomial.coeff β (P y * Q y)) := by
    intro P hP Q hQ β
    simp_rw [MvPolynomial.coeff_mul]
    exact continuous_finsetSum _ fun p _ => (hP p.1).mul (hQ p.2)
  have hpow_coeff : ∀ (P : (Fin 9 → ℝ) → MvPolynomial (Fin 9) ℝ),
      (∀ β, Continuous (fun y => MvPolynomial.coeff β (P y))) →
      ∀ m β, Continuous (fun y => MvPolynomial.coeff β (P y ^ m)) := by
    intro P hP m
    induction m with
    | zero =>
      intro β
      have : (fun y : Fin 9 → ℝ => MvPolynomial.coeff β (P y ^ 0)) =
          fun _ => MvPolynomial.coeff β (1 : MvPolynomial (Fin 9) ℝ) := by funext y; simp
      rw [this]; exact continuous_const
    | succ m ih =>
      intro β
      simp_rw [pow_succ]
      exact hpoly_coeff (fun y => P y ^ m) ih P hP β
  have hbase : ∀ β, Continuous (fun y : Fin 9 → ℝ =>
      MvPolynomial.coeff β (∑ i : Fin 9, (MvPolynomial.X i - MvPolynomial.C (y i)) ^ 2)) := by
    intro β
    simp_rw [MvPolynomial.coeff_sum]
    refine continuous_finsetSum _ fun i _ => ?_
    refine hpow_coeff (fun y => MvPolynomial.X i - MvPolynomial.C (y i)) (fun γ => ?_) 2 β
    simp_rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
    refine continuous_const.sub ?_
    split_ifs
    · exact continuous_apply i
    · exact continuous_const
  unfold polyKer
  simp_rw [MvPolynomial.coeff_sum]
  refine continuous_finsetSum _ fun m _ => ?_
  refine hpoly_coeff _ (fun γ => ?_) _ (hpow_coeff _ hbase m) α
  simp_rw [MvPolynomial.coeff_C]
  exact continuous_const

private lemma exists_poly_approx_C2 {R R' ε : ℝ} (hR : 0 < R) (hRR' : R < R') (hε : 0 < ε)
    {F : ℝ^9 → ℝ} (hF : ContDiffOn ℝ 2 F (Metric.ball 0 R')) :
    ∃ P : MvPolynomial (Fin 9) ℝ, ∀ x ∈ Metric.closedBall (0 : ℝ^9) R,
      |evalE P x - F x| < ε ∧
      (∀ i : Fin 9, |pderivE i (evalE P) x - pderivE i F x| < ε) ∧
      (∀ i j : Fin 9, |pderivE j (pderivE i (evalE P)) x - pderivE j (pderivE i F) x| < ε) := by
  let rIn : ℝ := (3 * R + R') / 4
  let rOut : ℝ := (R + 3 * R') / 4
  have hrIn_gt : R < rIn := by dsimp [rIn]; linarith
  have hrIn_pos : 0 < rIn := by linarith
  have hrIn_lt_rOut : rIn < rOut := by dsimp [rIn, rOut]; linarith
  have hrOut_lt : rOut < R' := by dsimp [rOut]; linarith
  let b : ContDiffBump (0 : ℝ^9) := ⟨rIn, rOut, hrIn_pos, hrIn_lt_rOut⟩
  let G : ℝ^9 → ℝ := fun x => b x * F x
  have hG_supp : ∀ x : ℝ^9, rOut ≤ ‖x‖ → G x = 0 := by
    intro x hx
    dsimp [G]
    rw [b.zero_of_le_dist (by simpa [dist_zero_right] using hx), zero_mul]
  have hG_eq_F : ∀ x ∈ Metric.ball (0 : ℝ^9) rIn, G x = F x := by
    intro x hx
    dsimp [G]
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_mul]
  have hG_cd2 : ContDiff ℝ 2 G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < R'
    · have hx_ball : x ∈ Metric.ball (0 : ℝ^9) R' := by rwa [Metric.mem_ball, dist_zero_right]
      exact (b.contDiff (n := 2)).contDiffAt.mul (hF.contDiffAt (Metric.isOpen_ball.mem_nhds hx_ball))
    · have hgt : rOut < ‖x‖ := by linarith [not_lt.mp hx]
      have hev : G =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {z : ℝ^9 | rOut < ‖z‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds hgt] with z hz
        exact hG_supp z hz.le
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hG_pd_eq : ∀ x ∈ Metric.closedBall (0 : ℝ^9) R,
      G x = F x ∧
      (∀ i : Fin 9, pderivE i G x = pderivE i F x) ∧
      (∀ i j : Fin 9, pderivE j (pderivE i G) x = pderivE j (pderivE i F) x) := by
    intro x hx
    have hx_in : x ∈ Metric.ball (0 : ℝ^9) rIn := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hev : G =ᶠ[𝓝 x] F := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx_in] with z hz
      exact hG_eq_F z hz
    refine ⟨hG_eq_F x hx_in, fun i => ?_, fun i j => ?_⟩
    · simp only [pderivE, hev.fderiv_eq]
    · have hev1 : pderivE i G =ᶠ[𝓝 x] pderivE i F := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx_in] with z hz
        have hevz : G =ᶠ[𝓝 z] F := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
          exact hG_eq_F w hw
        simp only [pderivE, hevz.fderiv_eq]
      simp only [pderivE, hev1.fderiv_eq]
  have hG_pd_supp : ∀ i : Fin 9, ∀ x : ℝ^9, rOut + 1 ≤ ‖x‖ → pderivE i G x = 0 := by
    intro i x hx
    have hev : G =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {z : ℝ^9 | rOut < ‖z‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (show x ∈ {z : ℝ^9 | rOut < ‖z‖} by dsimp; linarith)] with z hz
      exact hG_supp z hz.le
    simp [pderivE, hev.fderiv_eq]
  have hG_pd2_supp : ∀ i j : Fin 9, ∀ x : ℝ^9, rOut + 2 ≤ ‖x‖ → pderivE j (pderivE i G) x = 0 := by
    intro i j x hx
    have hev : pderivE i G =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {z : ℝ^9 | rOut + 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (show x ∈ {z : ℝ^9 | rOut + 1 < ‖z‖} by dsimp; linarith)] with z hz
      exact hG_pd_supp i z hz.le
    simp [pderivE, hev.fderiv_eq]
  have hG_pd_cd1 : ∀ i : Fin 9, ContDiff ℝ 1 (pderivE i G) := fun i =>
    contDiff_iff_contDiffAt.mpr fun x => contDiffAt_pderivE (n := 1) hG_cd2.contDiffAt i
  have hG_pd2_cont : ∀ i j : Fin 9, Continuous (pderivE j (pderivE i G)) := fun i j =>
    (contDiff_iff_contDiffAt.mpr fun x => contDiffAt_pderivE (n := 0) (hG_pd_cd1 i).contDiffAt j).continuous
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := conv9_approx hG_cd2.continuous hG_supp (half_pos hε)
  have hδ1_ex : ∀ i : Fin 9, ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, δ₁ ≤ δ → ∀ x : ℝ^9,
      |conv9 (pderivE i G) δ x - pderivE i G x| < ε / 2 := fun i =>
    conv9_approx (hG_pd_cd1 i).continuous (hG_pd_supp i) (half_pos hε)
  have hδ2_ex : ∀ p : Fin 9 × Fin 9, ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ δ : ℝ, δ₂ ≤ δ → ∀ x : ℝ^9,
      |conv9 (pderivE p.2 (pderivE p.1 G)) δ x - pderivE p.2 (pderivE p.1 G) x| < ε / 2 := fun p =>
    conv9_approx (hG_pd2_cont p.1 p.2) (hG_pd2_supp p.1 p.2) (half_pos hε)
  choose δ₁ hδ₁_pos hδ₁ using hδ1_ex
  choose δ₂ hδ₂_pos hδ₂ using hδ2_ex
  let δ : ℝ := max δ₀ (max (Finset.univ.sup' Finset.univ_nonempty δ₁)
    (Finset.univ.sup' Finset.univ_nonempty δ₂))
  have hδ_pos : 0 < δ := lt_of_lt_of_le hδ₀_pos (le_max_left _ _)
  have hδ_ge0 : δ₀ ≤ δ := le_max_left _ _
  have hδ_ge1 : ∀ i : Fin 9, δ₁ i ≤ δ := fun i =>
    le_trans (Finset.le_sup' δ₁ (Finset.mem_univ i)) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hδ_ge2 : ∀ i j : Fin 9, δ₂ (i, j) ≤ δ := fun i j =>
    le_trans (Finset.le_sup' δ₂ (Finset.mem_univ (i, j))) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hH_approx0 : ∀ x : ℝ^9, |conv9 G δ x - G x| < ε / 2 := hδ₀ δ hδ_ge0
  have hH_approx1 : ∀ i : Fin 9, ∀ x : ℝ^9, |pderivE i (conv9 G δ) x - pderivE i G x| < ε / 2 := by
    intro i x
    rw [pderivE_conv9 hδ_pos (hG_cd2.of_le (by norm_num)) hG_supp]
    exact hδ₁ i δ (hδ_ge1 i) x
  have hH_approx2 : ∀ i j : Fin 9, ∀ x : ℝ^9,
      |pderivE j (pderivE i (conv9 G δ)) x - pderivE j (pderivE i G) x| < ε / 2 := by
    intro i j x
    have heq : pderivE i (conv9 G δ) = conv9 (pderivE i G) δ :=
      funext fun z => pderivE_conv9 hδ_pos (hG_cd2.of_le (by norm_num)) hG_supp i z
    rw [heq, pderivE_conv9 hδ_pos (hG_pd_cd1 i) (hG_pd_supp i)]
    exact hδ₂ (i, j) δ (hδ_ge2 i j) x
  let c : ℝ := (δ / Real.sqrt Real.pi) ^ 9
  have hc_pos : 0 < c := by
    have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  let R₀ : ℝ := rOut + 1
  let Kset : Set (Fin 9 → ℝ) := Metric.closedBall 0 R₀
  have hK_comp : IsCompact Kset := isCompact_closedBall 0 R₀
  have hK_meas : MeasurableSet Kset := isClosed_closedBall.measurableSet
  have hK_fin : volume Kset < ⊤ := hK_comp.measure_lt_top
  let V : ℝ := (volume Kset).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  obtain ⟨MG, hMG_nn, hMG⟩ := bounded_of_zero_outside hG_cd2.continuous hG_supp
  have hG_out : ∀ y : Fin 9 → ℝ, y ∉ Kset → G (WithLp.toLp 2 y) = 0 := by
    intro y hy
    apply hG_supp
    have hnorm_le : ‖y‖ ≤ ‖WithLp.toLp 2 y‖ := norm_pi_le_toLp y
    have hlt : R₀ < ‖y‖ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      exact lt_of_not_ge hy
    linarith
  let Dxy : ℝ := R + R₀
  let B : ℝ := 9 * δ ^ 2 * Dxy ^ 2
  let mult : ℝ := (V + 1) * (MG + 1) * c * (1 + 2 * δ ^ 2 * Dxy + 2 * δ ^ 2 + 4 * δ ^ 4 * Dxy ^ 2)
  have hmult_pos : 0 < mult := by
    have hD : 0 < Dxy := by dsimp [Dxy, R₀]; linarith
    positivity
  let η : ℝ := (ε / 2) / mult
  have hη_pos : 0 < η := div_pos (half_pos hε) hmult_pos
  obtain ⟨M, hM_ge2, hM_approx⟩ := taylorExp_approx (by positivity : 0 ≤ B) hη_pos
  let S_M : Finset (Fin 9 →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin 9 => Finset.range (2 * M + 1)).image
      (fun f => Finsupp.equivFunOnFinite.symm f)
  let P : MvPolynomial (Fin 9) ℝ :=
    ∑ α ∈ S_M, MvPolynomial.monomial α
      (∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * MvPolynomial.coeff α (polyKer c δ M y))
  have hP_eval : ∀ x : ℝ^9, evalE P x =
      ∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * kernelEval c δ (taylorExp M) x y := by
    intro x
    have hcoeff_int : ∀ α : Fin 9 →₀ ℕ,
        Integrable (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * MvPolynomial.coeff α (polyKer c δ M y)) := by
      intro α
      have hcont : Continuous (fun y : Fin 9 → ℝ =>
          G (WithLp.toLp 2 y) * MvPolynomial.coeff α (polyKer c δ M y)) :=
        (hG_cd2.continuous.comp (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous).mul
          (continuous_coeff_polyKer c δ M α)
      have h1 : IntegrableOn (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * MvPolynomial.coeff α (polyKer c δ M y)) Kset :=
        hcont.continuousOn.integrableOn_compact hK_comp
      have heq : (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * MvPolynomial.coeff α (polyKer c δ M y)) =
          Kset.indicator (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * MvPolynomial.coeff α (polyKer c δ M y)) := by
        funext y; by_cases hy : y ∈ Kset
        · simp [Set.indicator_of_mem hy]
        · simp [Set.indicator_of_notMem hy, hG_out y hy]
      rw [heq]; exact h1.integrable_indicator hK_meas
    have hsupp_sub : ∀ y : Fin 9 → ℝ, (polyKer c δ M y).support ⊆ S_M := by
      intro y α hα
      have hdeg := MvPolynomial.le_totalDegree hα
      have htd := polyKer_totalDegree_le c δ M y
      have hle : ∀ m : Fin 9, α m < 2 * M + 1 := by
        intro m
        have hsum : ∑ k : Fin 9, α k ≤ 2 * M := by
          have : ∑ k : Fin 9, α k = α.sum fun _ n => n := by simp [Finsupp.sum_fintype]
          omega
        have h1 : α m ≤ ∑ k : Fin 9, α k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
        omega
      refine Finset.mem_image.mpr ⟨fun m => α m, ?_, by ext m; rfl⟩
      exact Fintype.mem_piFinset.mpr fun m => Finset.mem_range.mpr (hle m)
    have h1 : evalE P x = ∑ α ∈ S_M,
        (∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * MvPolynomial.coeff α (polyKer c δ M y)) *
          ∏ m : Fin 9, (x m) ^ (α m) := by
      unfold evalE P
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
      intro m; simp
    rw [h1]
    have h2 : ∑ α ∈ S_M,
        (∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * MvPolynomial.coeff α (polyKer c δ M y)) *
          ∏ m : Fin 9, (x m) ^ (α m) =
        ∫ y : Fin 9 → ℝ, ∑ α ∈ S_M,
          (G (WithLp.toLp 2 y) * MvPolynomial.coeff α (polyKer c δ M y)) *
            ∏ m : Fin 9, (x m) ^ (α m) := by
      symm
      rw [integral_finsetSum S_M fun α _ => (hcoeff_int α).mul_const _]
      refine Finset.sum_congr rfl fun α _ => integral_mul_const _ _
    rw [h2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← evalE_polyKer c δ M y x]
    have hsum_eq : ∑ α ∈ S_M, (G (WithLp.toLp 2 y) * MvPolynomial.coeff α (polyKer c δ M y)) *
          ∏ m : Fin 9, (x m) ^ (α m) =
        G (WithLp.toLp 2 y) * ∑ α ∈ S_M,
          MvPolynomial.coeff α (polyKer c δ M y) * ∏ m : Fin 9, (x m) ^ (α m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
    rw [hsum_eq]
    congr 1
    unfold evalE
    conv_rhs => rw [(polyKer c δ M y).as_sum]
    rw [map_sum]
    symm
    have hcongr_supp : ∑ α ∈ (polyKer c δ M y).support,
        (MvPolynomial.eval fun i => x.ofLp i) ((MvPolynomial.monomial α) (MvPolynomial.coeff α (polyKer c δ M y))) =
        ∑ α ∈ (polyKer c δ M y).support, MvPolynomial.coeff α (polyKer c δ M y) * ∏ m : Fin 9, (x m) ^ (α m) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
      intro m; simp
    rw [hcongr_supp]
    refine Finset.sum_subset (hsupp_sub y) fun α _ hα => ?_
    simp [MvPolynomial.notMem_support_iff.mp hα]
  have hH_eval : ∀ x : ℝ^9, conv9 G δ x =
      ∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * kernelEval c δ Real.exp x y := by
    intro x
    rw [conv9_eq_kernel_integral]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [gauss9_eq]; rfl
  have hint_diff : ∀ (f : (Fin 9 → ℝ) → ℝ) (Bdiff : ℝ), 0 ≤ Bdiff →
      Continuous f → (∀ y ∈ Kset, |f y| ≤ Bdiff) →
      |∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * f y| ≤ V * MG * Bdiff := by
    intro f Bdiff hBdiff hf_cont hf_bd
    have hprod_int : Integrable (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * f y) := by
      have h1 : IntegrableOn (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * f y) Kset :=
        ((hG_cd2.continuous.comp (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous).mul hf_cont).continuousOn.integrableOn_compact hK_comp
      have heq : (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * f y) =
          Kset.indicator (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * f y) := by
        funext y; by_cases hy : y ∈ Kset
        · simp [Set.indicator_of_mem hy]
        · simp [Set.indicator_of_notMem hy, hG_out y hy]
      rw [heq]; exact h1.integrable_indicator hK_meas
    have hind_int : Integrable (Kset.indicator (fun _ : Fin 9 → ℝ => MG * Bdiff)) :=
      (continuousOn_const (c := MG * Bdiff)).integrableOn_compact hK_comp |>.integrable_indicator hK_meas
    calc |∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * f y|
        ≤ ∫ y : Fin 9 → ℝ, |G (WithLp.toLp 2 y) * f y| := abs_integral_le_integral_abs
      _ ≤ ∫ y : Fin 9 → ℝ, Kset.indicator (fun _ : Fin 9 → ℝ => MG * Bdiff) y := by
        refine integral_mono hprod_int.abs hind_int fun y => ?_
        by_cases hy : y ∈ Kset
        · simp only [Set.indicator_of_mem hy, abs_mul]
          exact mul_le_mul (hMG _) (hf_bd y hy) (abs_nonneg _) hMG_nn
        · simp [Set.indicator_of_notMem hy, hG_out y hy]
      _ = V * MG * Bdiff := by
        rw [integral_indicator_const _ hK_meas, Measure.real_def, smul_eq_mul]
        dsimp [V]; ring
  have hcoord_bd : ∀ x ∈ Metric.closedBall (0 : ℝ^9) R, ∀ y ∈ Kset, ∀ m : Fin 9, |x m - y m| ≤ Dxy := by
    intro x hx y hy m
    have hxR : ‖x‖ ≤ R := by rwa [Metric.mem_closedBall, dist_zero_right] at hx
    have hxm : |x m| ≤ R := (PiLp.norm_apply_le (p := (2 : ENNReal)) x m).trans hxR
    have hyR : ‖y‖ ≤ R₀ := by rwa [Metric.mem_closedBall, dist_zero_right] at hy
    have hym : |y m| ≤ R₀ := (norm_le_pi_norm y m).trans hyR
    have := abs_sub (x m) (y m)
    dsimp [Dxy]; linarith
  have hs_bd : ∀ x ∈ Metric.closedBall (0 : ℝ^9) R, ∀ y ∈ Kset,
      |-(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2| ≤ B := by
    intro x hx y hy
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < δ ^ 2),
      abs_of_nonneg (Finset.sum_nonneg fun m _ => sq_nonneg _)]
    have hsum : ∑ m : Fin 9, (x m - y m) ^ 2 ≤ 9 * Dxy ^ 2 := by
      have h9 : (9 : ℝ) * Dxy ^ 2 = ∑ _m : Fin 9, Dxy ^ 2 := by simp
      rw [h9]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [← sq_abs (x m - y m)]
      have hD : 0 ≤ Dxy := by dsimp [Dxy, R₀]; linarith
      exact sq_le_sq' (by linarith [abs_nonneg (x m - y m)]) (hcoord_bd x hx y hy m)
    dsimp [B]
    nlinarith [sq_nonneg δ]
  have hderiv_te1 : deriv (taylorExp M) = taylorExp (M - 1) := by
    have hM1 : M = (M - 1) + 1 := by omega
    conv_lhs => rw [hM1]
    exact deriv_taylorExp (M - 1)
  have hderiv_te2 : deriv (deriv (taylorExp M)) = taylorExp (M - 2) := by
    rw [hderiv_te1]
    have hM2 : M - 1 = (M - 2) + 1 := by omega
    conv_lhs => rw [hM2]
    exact deriv_taylorExp (M - 2)
  have hVMc_pos : 0 < (V + 1) * (MG + 1) * c :=
    mul_pos (mul_pos (by linarith) (by linarith)) hc_pos
  have hVMc_le : V * MG * c ≤ (V + 1) * (MG + 1) * c :=
    mul_le_mul_of_nonneg_right (by nlinarith) hc_pos.le
  have hbound_eta : ∀ t : ℝ, 0 ≤ t →
      t < 1 + 2 * δ ^ 2 * Dxy + 2 * δ ^ 2 + 4 * δ ^ 4 * Dxy ^ 2 →
      V * MG * (c * t * η) < ε / 2 := by
    intro t ht_nn ht_lt
    have h1 : V * MG * c * t < mult := by
      calc V * MG * c * t
          ≤ (V + 1) * (MG + 1) * c * t := mul_le_mul_of_nonneg_right hVMc_le ht_nn
        _ < (V + 1) * (MG + 1) * c * (1 + 2 * δ ^ 2 * Dxy + 2 * δ ^ 2 + 4 * δ ^ 4 * Dxy ^ 2) :=
            mul_lt_mul_of_pos_left ht_lt hVMc_pos
    calc V * MG * (c * t * η) = (V * MG * c * t) * η := by ring
      _ < mult * η := mul_lt_mul_of_pos_right h1 hη_pos
      _ = ε / 2 := by dsimp [η]; field_simp [hmult_pos.ne']
  refine ⟨P, fun x hx => ?_⟩
  obtain ⟨hGF, hGF1, hGF2⟩ := hG_pd_eq x hx
  have hP_sub_H0 : |evalE P x - conv9 G δ x| < ε / 2 := by
    rw [hP_eval x, hH_eval x]
    have hsub : (∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * kernelEval c δ (taylorExp M) x y) -
        (∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * kernelEval c δ Real.exp x y) =
        ∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) *
          (kernelEval c δ (taylorExp M) x y - kernelEval c δ Real.exp x y) := by
      have hint_ker : ∀ φ : ℝ → ℝ, Continuous φ →
          Integrable (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * kernelEval c δ φ x y) := by
        intro φ hφ
        have hcont : Continuous (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * kernelEval c δ φ x y) :=
          (hG_cd2.continuous.comp (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous).mul
            (continuous_const.mul (hφ.comp (continuous_const.mul
              (continuous_finsetSum _ fun m _ => (continuous_const.sub (continuous_apply m)).pow 2))))
        have h1 : IntegrableOn (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * kernelEval c δ φ x y) Kset :=
          hcont.continuousOn.integrableOn_compact hK_comp
        have heq : (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * kernelEval c δ φ x y) =
            Kset.indicator (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * kernelEval c δ φ x y) := by
          funext y; by_cases hy : y ∈ Kset
          · simp [Set.indicator_of_mem hy]
          · simp [Set.indicator_of_notMem hy, hG_out y hy]
        rw [heq]; exact h1.integrable_indicator hK_meas
      rw [← integral_sub (hint_ker _ (contDiff_taylorExp M).continuous) (hint_ker _ Real.continuous_exp)]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [hsub]
    have hle := hint_diff (fun y => kernelEval c δ (taylorExp M) x y - kernelEval c δ Real.exp x y)
      (c * η) (by positivity)
      ((continuous_const.mul ((contDiff_taylorExp M).continuous.comp (continuous_const.mul
        (continuous_finsetSum _ fun m _ => (continuous_const.sub (continuous_apply m)).pow 2)))).sub
       (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun m _ => (continuous_const.sub (continuous_apply m)).pow 2)))))
      (fun y hy => by
        unfold kernelEval
        rw [← mul_sub, abs_mul, abs_of_pos hc_pos, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (hM_approx _ (hs_bd x hx y hy)).1.le hc_pos.le)
    have hlt : V * MG * (c * η) < ε / 2 := by
      have hD : 0 < Dxy := by dsimp [Dxy, R₀]; linarith
      have ht : (1 : ℝ) < 1 + 2 * δ ^ 2 * Dxy + 2 * δ ^ 2 + 4 * δ ^ 4 * Dxy ^ 2 := by
        have : 0 < 2 * δ ^ 2 * Dxy + 2 * δ ^ 2 + 4 * δ ^ 4 * Dxy ^ 2 := by positivity
        linarith
      simpa using hbound_eta 1 zero_le_one ht
    linarith
  refine ⟨by
      rw [← hGF, show evalE P x - G x = (evalE P x - conv9 G δ x) + (conv9 G δ x - G x) by ring]
      have := abs_add_le (evalE P x - conv9 G δ x) (conv9 G δ x - G x)
      linarith [hP_sub_H0, hH_approx0 x],
    fun i => ?_, fun i j => ?_⟩
  · have hP1 : pderivE i (evalE P) x =
        ∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * pderivE i (fun z => kernelEval c δ (taylorExp M) z y) x := by
      rw [funext hP_eval]
      exact pderivE_kernel_integral hG_cd2.continuous hG_supp ((contDiff_taylorExp M).of_le two_le_infty) i x
    have hH1 : pderivE i (conv9 G δ) x =
        ∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * pderivE i (fun z => kernelEval c δ Real.exp z y) x := by
      rw [funext hH_eval]
      exact pderivE_kernel_integral hG_cd2.continuous hG_supp (Real.contDiff_exp.of_le le_top) i x
    have hP_sub_H1 : |pderivE i (evalE P) x - pderivE i (conv9 G δ) x| < ε / 2 := by
      rw [hP1, hH1]
      have hdiff1 : ∀ y, pderivE i (fun z => kernelEval c δ (taylorExp M) z y) x -
          pderivE i (fun z => kernelEval c δ Real.exp z y) x =
          c * (-(2 * δ ^ 2 * (x i - y i))) *
            (taylorExp (M - 1) (-(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2) -
             Real.exp (-(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2)) := by
        intro y
        rw [pderivE_kernelEval ((contDiff_taylorExp M).of_le two_le_infty),
          pderivE_kernelEval (Real.contDiff_exp.of_le le_top), hderiv_te1, Real.deriv_exp]
        ring
      have hint_d1 : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ →
          Integrable (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * pderivE i (fun z => kernelEval c δ φ z y) x) := by
        intro φ hφ
        have hφ' : Continuous (deriv φ) :=
          ((contDiff_succ_iff_deriv.mp (hφ.of_le (by norm_num : ((1 : ℕ) + 1 : WithTop ℕ∞) ≤ 2))).2.2).continuous
        have hcont : Continuous (fun y : Fin 9 → ℝ =>
            G (WithLp.toLp 2 y) * pderivE i (fun z => kernelEval c δ φ z y) x) := by
          simp_rw [pderivE_kernelEval hφ]
          exact (hG_cd2.continuous.comp (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous).mul
            ((continuous_const.mul ((continuous_const.mul (continuous_const.sub (continuous_apply i))).neg)).mul
              (hφ'.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun m _ =>
                (continuous_const.sub (continuous_apply m)).pow 2))))
        have h1 : IntegrableOn (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * pderivE i (fun z => kernelEval c δ φ z y) x) Kset :=
          hcont.continuousOn.integrableOn_compact hK_comp
        have heq : (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * pderivE i (fun z => kernelEval c δ φ z y) x) =
            Kset.indicator (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * pderivE i (fun z => kernelEval c δ φ z y) x) := by
          funext y; by_cases hy : y ∈ Kset
          · simp [Set.indicator_of_mem hy]
          · simp [Set.indicator_of_notMem hy, hG_out y hy]
        rw [heq]; exact h1.integrable_indicator hK_meas
      rw [← integral_sub (hint_d1 _ ((contDiff_taylorExp M).of_le two_le_infty))
        (hint_d1 _ (Real.contDiff_exp.of_le le_top))]
      have hcongr : (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * pderivE i (fun z => kernelEval c δ (taylorExp M) z y) x -
            G (WithLp.toLp 2 y) * pderivE i (fun z => kernelEval c δ Real.exp z y) x) =
          fun y => G (WithLp.toLp 2 y) * (pderivE i (fun z => kernelEval c δ (taylorExp M) z y) x -
            pderivE i (fun z => kernelEval c δ Real.exp z y) x) := funext fun y => by ring
      rw [hcongr]
      have hcont_f : Continuous (fun y : Fin 9 → ℝ =>
          pderivE i (fun z => kernelEval c δ (taylorExp M) z y) x -
            pderivE i (fun z => kernelEval c δ Real.exp z y) x) := by
        simp_rw [hdiff1]
        exact (continuous_const.mul ((continuous_const.mul (continuous_const.sub (continuous_apply i))).neg)).mul
          (((contDiff_taylorExp (M - 1)).continuous.comp (continuous_const.mul
            (continuous_finsetSum Finset.univ fun m _ => (continuous_const.sub (continuous_apply m)).pow 2))).sub
           (Real.continuous_exp.comp (continuous_const.mul
            (continuous_finsetSum Finset.univ fun m _ => (continuous_const.sub (continuous_apply m)).pow 2))))
      have hD_pos : 0 < Dxy := by dsimp [Dxy, R₀]; linarith
      have hle := hint_diff _ (c * (2 * δ ^ 2 * Dxy) * η) (by positivity) hcont_f (fun y hy => by
        rw [hdiff1 y, abs_mul, abs_mul, abs_of_pos hc_pos, abs_neg, abs_mul,
          abs_of_pos (by positivity : 0 < 2 * δ ^ 2), abs_sub_comm (taylorExp (M - 1) _)]
        have hc1 := hcoord_bd x hx y hy i
        have hc2 := (hM_approx _ (hs_bd x hx y hy)).2.1.le
        have h1 : 2 * δ ^ 2 * |x i - y i| ≤ 2 * δ ^ 2 * Dxy :=
          mul_le_mul_of_nonneg_left hc1 (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hc_pos.le) hc2 (abs_nonneg _) (by positivity))
      have hlt : V * MG * (c * (2 * δ ^ 2 * Dxy) * η) < ε / 2 :=
        hbound_eta (2 * δ ^ 2 * Dxy) (by positivity) (by
          have : 0 < 1 + 2 * δ ^ 2 + 4 * δ ^ 4 * Dxy ^ 2 := by positivity
          linarith)
      linarith
    rw [← hGF1 i, show pderivE i (evalE P) x - pderivE i G x =
      (pderivE i (evalE P) x - pderivE i (conv9 G δ) x) + (pderivE i (conv9 G δ) x - pderivE i G x) by ring]
    have := abs_add_le (pderivE i (evalE P) x - pderivE i (conv9 G δ) x) (pderivE i (conv9 G δ) x - pderivE i G x)
    linarith [hP_sub_H1, hH_approx1 i x]
  · have hP2 : pderivE j (pderivE i (evalE P)) x =
        ∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * pderivE j (pderivE i (fun z => kernelEval c δ (taylorExp M) z y)) x := by
      rw [funext hP_eval]
      exact pderivE2_kernel_integral hG_cd2.continuous hG_supp ((contDiff_taylorExp M).of_le two_le_infty) i j x
    have hH2 : pderivE j (pderivE i (conv9 G δ)) x =
        ∫ y : Fin 9 → ℝ, G (WithLp.toLp 2 y) * pderivE j (pderivE i (fun z => kernelEval c δ Real.exp z y)) x := by
      rw [funext hH_eval]
      exact pderivE2_kernel_integral hG_cd2.continuous hG_supp (Real.contDiff_exp.of_le le_top) i j x
    have hP_sub_H2 : |pderivE j (pderivE i (evalE P)) x - pderivE j (pderivE i (conv9 G δ)) x| < ε / 2 := by
      rw [hP2, hH2]
      have hdiff2 : ∀ y, pderivE j (pderivE i (fun z => kernelEval c δ (taylorExp M) z y)) x -
          pderivE j (pderivE i (fun z => kernelEval c δ Real.exp z y)) x =
          c * ((if i = j then -(2 * δ ^ 2) else 0) *
              (taylorExp (M - 1) (-(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2) -
               Real.exp (-(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2)) +
            4 * δ ^ 4 * (x i - y i) * (x j - y j) *
              (taylorExp (M - 2) (-(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2) -
               Real.exp (-(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2))) := by
        intro y
        rw [pderivE2_kernelEval ((contDiff_taylorExp M).of_le two_le_infty),
          pderivE2_kernelEval (Real.contDiff_exp.of_le le_top), hderiv_te2, hderiv_te1,
          Real.deriv_exp, Real.deriv_exp]
        ring
      have hint_d2 : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ →
          Integrable (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * pderivE j (pderivE i (fun z => kernelEval c δ φ z y)) x) := by
        intro φ hφ
        have hφ' : ContDiff ℝ 1 (deriv φ) :=
          (contDiff_succ_iff_deriv.mp (hφ.of_le (by norm_num : ((1 : ℕ) + 1 : WithTop ℕ∞) ≤ 2))).2.2
        have hφ'' : Continuous (deriv (deriv φ)) := (contDiff_one_iff_deriv.mp hφ').2
        have hcont : Continuous (fun y : Fin 9 → ℝ =>
            G (WithLp.toLp 2 y) * pderivE j (pderivE i (fun z => kernelEval c δ φ z y)) x) := by
          simp_rw [pderivE2_kernelEval hφ]
          have hqc : Continuous (fun y : Fin 9 → ℝ => -(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2) :=
            continuous_const.mul (continuous_finsetSum _ fun m _ => (continuous_const.sub (continuous_apply m)).pow 2)
          exact (hG_cd2.continuous.comp (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous).mul
            (continuous_const.mul ((continuous_const.mul (hφ'.continuous.comp hqc)).add
              (((continuous_const.mul (continuous_const.sub (continuous_apply i))).mul
                (continuous_const.sub (continuous_apply j))).mul (hφ''.comp hqc))))
        have h1 : IntegrableOn (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * pderivE j (pderivE i (fun z => kernelEval c δ φ z y)) x) Kset :=
          hcont.continuousOn.integrableOn_compact hK_comp
        have heq : (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * pderivE j (pderivE i (fun z => kernelEval c δ φ z y)) x) =
            Kset.indicator (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * pderivE j (pderivE i (fun z => kernelEval c δ φ z y)) x) := by
          funext y; by_cases hy : y ∈ Kset
          · simp [Set.indicator_of_mem hy]
          · simp [Set.indicator_of_notMem hy, hG_out y hy]
        rw [heq]; exact h1.integrable_indicator hK_meas
      rw [← integral_sub (hint_d2 _ ((contDiff_taylorExp M).of_le two_le_infty))
        (hint_d2 _ (Real.contDiff_exp.of_le le_top))]
      have hcongr : (fun y : Fin 9 → ℝ => G (WithLp.toLp 2 y) * pderivE j (pderivE i (fun z => kernelEval c δ (taylorExp M) z y)) x -
            G (WithLp.toLp 2 y) * pderivE j (pderivE i (fun z => kernelEval c δ Real.exp z y)) x) =
          fun y => G (WithLp.toLp 2 y) * (pderivE j (pderivE i (fun z => kernelEval c δ (taylorExp M) z y)) x -
            pderivE j (pderivE i (fun z => kernelEval c δ Real.exp z y)) x) := funext fun y => by ring
      rw [hcongr]
      have hcont_f : Continuous (fun y : Fin 9 → ℝ =>
          pderivE j (pderivE i (fun z => kernelEval c δ (taylorExp M) z y)) x -
            pderivE j (pderivE i (fun z => kernelEval c δ Real.exp z y)) x) := by
        simp_rw [hdiff2]
        have hqc : Continuous (fun y : Fin 9 → ℝ => -(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2) :=
          continuous_const.mul (continuous_finsetSum _ fun m _ => (continuous_const.sub (continuous_apply m)).pow 2)
        exact continuous_const.mul
          ((continuous_const.mul (((contDiff_taylorExp (M - 1)).continuous.comp hqc).sub (Real.continuous_exp.comp hqc))).add
           (((continuous_const.mul (continuous_const.sub (continuous_apply i))).mul
             (continuous_const.sub (continuous_apply j))).mul
            (((contDiff_taylorExp (M - 2)).continuous.comp hqc).sub (Real.continuous_exp.comp hqc))))
      have hle := hint_diff _ (c * (2 * δ ^ 2 + 4 * δ ^ 4 * Dxy ^ 2) * η) (by positivity) hcont_f (fun y hy => by
        rw [hdiff2 y, abs_mul, abs_of_pos hc_pos]
        have htri := abs_add_le
          ((if i = j then -(2 * δ ^ 2) else 0) *
            (taylorExp (M - 1) (-(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2) -
             Real.exp (-(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2)))
          (4 * δ ^ 4 * (x i - y i) * (x j - y j) *
            (taylorExp (M - 2) (-(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2) -
             Real.exp (-(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2)))
        have h1 : |(if i = j then -(2 * δ ^ 2) else 0) *
            (taylorExp (M - 1) (-(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2) -
             Real.exp (-(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2))| ≤ 2 * δ ^ 2 * η := by
          rw [abs_mul, abs_sub_comm]
          have ha : |if i = j then -(2 * δ ^ 2) else 0| ≤ 2 * δ ^ 2 := by
            split_ifs
            · rw [abs_neg, abs_of_pos (by positivity)]
            · rw [abs_zero]; positivity
          exact mul_le_mul ha (hM_approx _ (hs_bd x hx y hy)).2.1.le (abs_nonneg _) (by positivity)
        have h2 : |4 * δ ^ 4 * (x i - y i) * (x j - y j) *
            (taylorExp (M - 2) (-(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2) -
             Real.exp (-(δ ^ 2) * ∑ m : Fin 9, (x m - y m) ^ 2))| ≤ 4 * δ ^ 4 * Dxy ^ 2 * η := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * δ ^ 4),
            abs_sub_comm (taylorExp (M - 2) _)]
          have hD_nn : 0 ≤ Dxy := by dsimp [Dxy, R₀]; linarith
          have hxy : |x i - y i| * |x j - y j| ≤ Dxy ^ 2 := by
            rw [sq]
            exact mul_le_mul (hcoord_bd x hx y hy i) (hcoord_bd x hx y hy j) (abs_nonneg _) hD_nn
          have hpre : 4 * δ ^ 4 * |x i - y i| * |x j - y j| ≤ 4 * δ ^ 4 * Dxy ^ 2 := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hxy (by positivity)
          exact mul_le_mul hpre (hM_approx _ (hs_bd x hx y hy)).2.2.le (abs_nonneg _) (by positivity)
        calc c * |_ + _| ≤ c * (2 * δ ^ 2 * η + 4 * δ ^ 4 * Dxy ^ 2 * η) :=
              mul_le_mul_of_nonneg_left (htri.trans (add_le_add h1 h2)) hc_pos.le
          _ = c * (2 * δ ^ 2 + 4 * δ ^ 4 * Dxy ^ 2) * η := by ring)
      have hlt : V * MG * (c * (2 * δ ^ 2 + 4 * δ ^ 4 * Dxy ^ 2) * η) < ε / 2 :=
        hbound_eta (2 * δ ^ 2 + 4 * δ ^ 4 * Dxy ^ 2) (by positivity) (by
          have hD : 0 < Dxy := by dsimp [Dxy, R₀]; linarith
          have : 0 < 1 + 2 * δ ^ 2 * Dxy := by positivity
          linarith)
      linarith
    rw [← hGF2 i j, show pderivE j (pderivE i (evalE P)) x - pderivE j (pderivE i G) x =
      (pderivE j (pderivE i (evalE P)) x - pderivE j (pderivE i (conv9 G δ)) x) +
      (pderivE j (pderivE i (conv9 G δ)) x - pderivE j (pderivE i G) x) by ring]
    have := abs_add_le (pderivE j (pderivE i (evalE P)) x - pderivE j (pderivE i (conv9 G δ)) x)
      (pderivE j (pderivE i (conv9 G δ)) x - pderivE j (pderivE i G) x)
    linarith [hP_sub_H2, hH_approx2 i j x]

end GaussianApprox

section MaxPrinciple

private lemma trace_lines_at {f : ℝ^9 → ℝ} {x : ℝ^9} (hf : ContDiffAt ℝ 2 f x) :
    (Δ f) x = ∑ i : Fin 9,
      deriv (deriv (fun t : ℝ => f (x + t • (EuclideanSpace.basisFun (Fin 9) ℝ i)))) 0 := by
  let b := EuclideanSpace.basisFun (Fin 9) ℝ
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f b) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  let d := b i
  have hnh : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hc : ContinuousAt (fun t : ℝ => x + t • d) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hev : (fun t : ℝ => deriv (fun s : ℝ => f (x + s • d)) t) =ᶠ[𝓝 0]
      (fun t : ℝ => fderiv ℝ f (x + t • d) d) := by
    filter_upwards [hc.tendsto.eventually (by simpa using hnh)] with t ht
    have hl : HasDerivAt (fun s : ℝ => x + s • d) d t := by
      simpa using (((hasDerivAt_id t).smul_const d).const_add x)
    exact (ht.hasFDerivAt.comp_hasDerivAt t hl).deriv
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • d) := by
    simpa using (h1.differentiableAt one_ne_zero).hasFDerivAt
  have hl0 : HasDerivAt (fun s : ℝ => x + s • d) d 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x)
  have hline : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • d))
      (fderiv ℝ (fderiv ℝ f) x d) 0 := hfd.comp_hasDerivAt 0 hl0
  have hcomp := hline.clm_apply (hasDerivAt_const (0 : ℝ) d)
  have hderiv2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • d) d)
      (iteratedFDeriv ℝ 2 f x ![d, d]) 0 := by
    rw [iteratedFDeriv_two_apply]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, add_zero] using hcomp
  rw [hev.deriv_eq, hderiv2.deriv]

private lemma laplacian_nonneg_of_isLocalMin {f : ℝ^9 → ℝ} {x : ℝ^9}
    (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMin f x) : 0 ≤ (Δ f) x := by
  rw [trace_lines_at hf]
  refine Finset.sum_nonneg fun i _ => ?_
  let d := EuclideanSpace.basisFun (Fin 9) ℝ i
  let g : ℝ → ℝ := fun t => f (x + t • d)
  have hc_line : ContinuousAt (fun t : ℝ => x + t • d) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hmin : IsLocalMin g 0 := by
    have hm' : ∀ᶠ y in 𝓝 x, f x ≤ f y := hm
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f x ≤ f (x + t • d) :=
      hc_line.tendsto.eventually (by simpa using hm')
    filter_upwards [hev] with t ht
    simpa [g] using ht
  by_contra! h
  have hc : ContinuousAt g 0 :=
    ContinuousAt.comp (f := fun t : ℝ => x + t • d) (g := f)
      (by simpa using hf.continuousAt) hc_line
  have hmax := isLocalMax_of_deriv_deriv_neg h hmin.deriv_eq_zero hc
  have eq : g =ᶠ[𝓝 0] fun _ => g 0 := (hmin.and hmax).mono fun t ht => le_antisymm ht.2 ht.1
  have hz : deriv (deriv g) 0 = 0 := by simpa using eq.deriv.deriv_eq
  linarith

private lemma ball_max_principle_screened {R : ℝ} (hR : 0 < R) {z : ℝ^9 → ℝ}
    (hz_reg : ContDiffOn ℝ 2 z (Metric.ball 0 R))
    (hz_cont : ContinuousOn z (Metric.closedBall 0 R))
    (hz_pde : ∀ x : ℝ^9, ‖x‖ < R → 0 ≤ -(Δ z) x + 2 * z x)
    (hz_bdry : ∀ x : ℝ^9, ‖x‖ = R → 0 ≤ z x) :
    ∀ x : ℝ^9, ‖x‖ ≤ R → 0 ≤ z x := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℝ^9) R) := isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : ℝ^9) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcomp.exists_isMinOn hne hz_cont
  intro x hx
  have hx_mem : x ∈ Metric.closedBall (0 : ℝ^9) R := by rwa [Metric.mem_closedBall, dist_zero_right]
  refine le_trans ?_ (hx₀_min hx_mem)
  have hx₀_le : ‖x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx₀_mem
  by_cases hbd : ‖x₀‖ = R
  · exact hz_bdry x₀ hbd
  · have hx₀_lt : ‖x₀‖ < R := lt_of_le_of_ne hx₀_le hbd
    have hx₀_ball : x₀ ∈ Metric.ball (0 : ℝ^9) R := by rwa [Metric.mem_ball, dist_zero_right]
    have hcd : ContDiffAt ℝ 2 z x₀ := hz_reg.contDiffAt (Metric.isOpen_ball.mem_nhds hx₀_ball)
    have hlmin : IsLocalMin z x₀ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx₀_ball] with y hy
      exact hx₀_min (Metric.ball_subset_closedBall hy)
    have hΔ : 0 ≤ (Δ z) x₀ := laplacian_nonneg_of_isLocalMin hcd hlmin
    have hpde := hz_pde x₀ hx₀_lt
    linarith


end MaxPrinciple

section IshiiLions

private lemma second_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} (hmax : IsLocalMax g 0)
    (hc : ContinuousAt g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra! h
  have hmin := isLocalMin_of_deriv_deriv_pos h hmax.deriv_eq_zero hc
  have heq : g =ᶠ[𝓝 0] fun _ => g 0 :=
    (hmin.and hmax).mono fun t ht => le_antisymm ht.2 ht.1
  have hz : deriv (deriv g) 0 = 0 := by simpa using heq.deriv.deriv_eq
  linarith

private lemma line_second_deriv {v : ℝ^9 → ℝ} {z : ℝ^9} (hv : ContDiffAt ℝ 2 v z) (e : ℝ^9) :
    HasDerivAt (fun t : ℝ => fderiv ℝ v (z + t • e) e)
      (iteratedFDeriv ℝ 2 v z ![e, e]) 0 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ v) z := hv.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ v) z := h1.differentiableAt one_ne_zero
  have hl : HasDerivAt (fun s : ℝ => z + s • e) e 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z)
  have hfd : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) z) (z + (0 : ℝ) • e) := by
    simpa using hd.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => fderiv ℝ v (z + s • e))
      (fderiv ℝ (fderiv ℝ v) z e) 0 := hfd.comp_hasDerivAt 0 hl
  have hcomp := hline.clm_apply (hasDerivAt_const (0 : ℝ) e)
  rw [iteratedFDeriv_two_apply]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, add_zero] using hcomp

private lemma line_second_deriv_neg {v : ℝ^9 → ℝ} {z : ℝ^9} (hv : ContDiffAt ℝ 2 v z) (e : ℝ^9) :
    HasDerivAt (fun t : ℝ => fderiv ℝ v (z + t • (-e)) (-e))
      (iteratedFDeriv ℝ 2 v z ![e, e]) 0 := by
  have h := line_second_deriv hv (-e)
  have heq : iteratedFDeriv ℝ 2 v z ![-e, -e] = iteratedFDeriv ℝ 2 v z ![e, e] := by
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, neg_apply, neg_neg]
  rwa [heq] at h

private lemma norm_sq_line_deriv (z w e : ℝ^9) (he : ‖e‖ = 1) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => ‖z + s • e - w‖ ^ 2)
      (2 * inner ℝ (z - w) e + 2 * t) t) ∧
    HasDerivAt (fun t : ℝ => 2 * inner ℝ (z - w) e + 2 * t) 2 0 := by
  have heq (t : ℝ) : ‖z + t • e - w‖ ^ 2 = ‖z - w‖ ^ 2 + 2 * inner ℝ (z - w) e * t + t ^ 2 := by
    have hsub : z + t • e - w = (z - w) + t • e := by abel
    rw [hsub, norm_add_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right]
    ring
  constructor
  · intro t
    simp_rw [heq]
    apply ((((hasDerivAt_id t).const_mul (2 * inner ℝ (z - w) e)).const_add
      (‖z - w‖ ^ 2)).add (hasDerivAt_pow 2 t)).congr_deriv
    simp
  · simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * inner ℝ (z - w) e))

private lemma exists_orthonormalBasis_first (u : ℝ^9) (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 9) ℝ (ℝ^9), b 0 = u := by
  let v : Fin 9 → ℝ^9 := fun _ => u
  have hv : Orthonormal ℝ (({(0 : Fin 9)} : Set (Fin 9)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = 0 := Set.mem_singleton_iff.mp hi
    have hj0 : j = 0 := Set.mem_singleton_iff.mp hj
    have hij : (⟨i, hi⟩ : ({(0 : Fin 9)} : Set (Fin 9))) = ⟨j, hj⟩ :=
      Subtype.ext (hi0.trans hj0.symm)
    simp [v, hij, hu]
  have hcard : Module.finrank ℝ (ℝ^9) = Fintype.card (Fin 9) := by simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b, hb 0 (Set.mem_singleton 0)⟩

private noncomputable def lipConst (r B A : ℝ) : ℝ :=
  let M := (2 * B + 1) / r ^ 2
  let L := r * (36 * M + 2 * A + 1)
  L + M * r

private lemma lipConst_nonneg {r B A : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    0 ≤ lipConst r B A := by
  dsimp [lipConst]
  positivity

private lemma ishii_lions_other_dir {v : ℝ^9 → ℝ} {x₀ x y e : ℝ^9} {r L M : ℝ}
    (hvx_cd : ContDiffAt ℝ 2 v x) (hvy_cd : ContDiffAt ℝ 2 v y)
    (hx_lt : ‖x - x₀‖ < r) (hy_lt : ‖y - x₀‖ < r) (he : ‖e‖ = 1)
    (hp_max : IsMaxOn (fun p : ℝ^9 × ℝ^9 =>
      v p.1 - v p.2 - L * (‖p.1 - p.2‖ - ‖p.1 - p.2‖ ^ 2 / (8 * r)) -
        M * (‖p.1 - x₀‖ ^ 2 + ‖p.2 - x₀‖ ^ 2))
      (Metric.closedBall x₀ r ×ˢ Metric.closedBall x₀ r) (x, y)) :
    iteratedFDeriv ℝ 2 v x ![e, e] - iteratedFDeriv ℝ 2 v y ![e, e] - 4 * M ≤ 0 := by
  let Φ : ℝ^9 × ℝ^9 → ℝ := fun p =>
    v p.1 - v p.2 - L * (‖p.1 - p.2‖ - ‖p.1 - p.2‖ ^ 2 / (8 * r)) -
      M * (‖p.1 - x₀‖ ^ 2 + ‖p.2 - x₀‖ ^ 2)
  let d : ℝ := ‖x - y‖
  let g : ℝ → ℝ := fun t => Φ (x + t • e, y + t • e)
  have hmax_g : IsLocalMax g 0 := by
    have h1 : ContinuousAt (fun t : ℝ => ‖x + t • e - x₀‖) 0 :=
      ((continuous_const.add (continuous_id.smul continuous_const)).sub
        continuous_const).norm.continuousAt
    have h2 : ContinuousAt (fun t : ℝ => ‖y + t • e - x₀‖) 0 :=
      ((continuous_const.add (continuous_id.smul continuous_const)).sub
        continuous_const).norm.continuousAt
    have hev1 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖x + t • e - x₀‖ < r :=
      h1.tendsto.eventually (Iio_mem_nhds (by simpa using hx_lt))
    have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖y + t • e - x₀‖ < r :=
      h2.tendsto.eventually (Iio_mem_nhds (by simpa using hy_lt))
    filter_upwards [hev1, hev2] with t ht1 ht2
    have hmem : (x + t • e, y + t • e) ∈ Metric.closedBall x₀ r ×ˢ Metric.closedBall x₀ r :=
      ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact ht1.le,
       by rw [Metric.mem_closedBall, dist_eq_norm]; exact ht2.le⟩
    have hle := hp_max hmem
    simpa only [g, Φ, Set.mem_ofPred_eq, zero_smul, add_zero] using hle
  have hgeq : g = fun t => v (x + t • e) - v (y + t • e) -
      L * (d - d ^ 2 / (8 * r)) - M * (‖x + t • e - x₀‖ ^ 2 + ‖y + t • e - x₀‖ ^ 2) := by
    funext t
    have hsub : (x + t • e) - (y + t • e) = x - y := by abel
    dsimp [g, Φ, d]
    rw [hsub]
  have hcont_g : ContinuousAt g 0 := by
    rw [hgeq]
    have hcx : ContinuousAt (fun t : ℝ => v (x + t • e)) 0 :=
      ContinuousAt.comp (f := fun t : ℝ => x + t • e) (g := v)
        (by simpa using hvx_cd.continuousAt)
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hcy : ContinuousAt (fun t : ℝ => v (y + t • e)) 0 :=
      ContinuousAt.comp (f := fun t : ℝ => y + t • e) (g := v)
        (by simpa using hvy_cd.continuousAt)
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hcr : ContinuousAt (fun t : ℝ => L * (d - d ^ 2 / (8 * r)) +
        M * (‖x + t • e - x₀‖ ^ 2 + ‖y + t • e - x₀‖ ^ 2)) 0 := by fun_prop
    have : (fun t : ℝ => v (x + t • e) - v (y + t • e) - L * (d - d ^ 2 / (8 * r)) -
        M * (‖x + t • e - x₀‖ ^ 2 + ‖y + t • e - x₀‖ ^ 2)) =
      (fun t => (v (x + t • e) - v (y + t • e)) -
        (L * (d - d ^ 2 / (8 * r)) + M * (‖x + t • e - x₀‖ ^ 2 + ‖y + t • e - x₀‖ ^ 2))) := by
      funext t; ring
    rw [this]
    exact (hcx.sub hcy).sub hcr
  have hdd_le : deriv (deriv g) 0 ≤ 0 := second_deriv_nonpos_of_isLocalMax hmax_g hcont_g
  have hnx := norm_sq_line_deriv x x₀ e he
  have hny := norm_sq_line_deriv y x₀ e he
  have hderiv_ev : (fun t => deriv g t) =ᶠ[𝓝 0]
      (fun t => fderiv ℝ v (x + t • e) e - fderiv ℝ v (y + t • e) e -
        M * ((2 * inner ℝ (x - x₀) e + 2 * t) + (2 * inner ℝ (y - x₀) e + 2 * t))) := by
    have hx_d : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ v (x + t • e) := by
      have hnh : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ v z :=
        (hvx_cd.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
      have hc : ContinuousAt (fun t : ℝ => x + t • e) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      exact hc.tendsto.eventually (by simpa using hnh)
    have hy_d : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ v (y + t • e) := by
      have hnh : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ v z :=
        (hvy_cd.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
      have hc : ContinuousAt (fun t : ℝ => y + t • e) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      exact hc.tendsto.eventually (by simpa using hnh)
    filter_upwards [hx_d, hy_d] with t hxd hyd
    rw [hgeq]
    have hlx : HasDerivAt (fun s : ℝ => x + s • e) e t := by
      simpa using (((hasDerivAt_id t).smul_const e).const_add x)
    have hly : HasDerivAt (fun s : ℝ => y + s • e) e t := by
      simpa using (((hasDerivAt_id t).smul_const e).const_add y)
    have hd1 : HasDerivAt (fun s => v (x + s • e)) (fderiv ℝ v (x + t • e) e) t :=
      hxd.hasFDerivAt.comp_hasDerivAt t hlx
    have hd2 : HasDerivAt (fun s => v (y + s • e)) (fderiv ℝ v (y + t • e) e) t :=
      hyd.hasFDerivAt.comp_hasDerivAt t hly
    exact (((hd1.sub hd2).sub_const (L * (d - d ^ 2 / (8 * r)))).sub
      (((hnx.1 t).add (hny.1 t)).const_mul M)).deriv
  have hdd_val : HasDerivAt
      (fun t => fderiv ℝ v (x + t • e) e - fderiv ℝ v (y + t • e) e -
        M * ((2 * inner ℝ (x - x₀) e + 2 * t) + (2 * inner ℝ (y - x₀) e + 2 * t)))
      (iteratedFDeriv ℝ 2 v x ![e, e] - iteratedFDeriv ℝ 2 v y ![e, e] - 4 * M) 0 := by
    have h1 := line_second_deriv hvx_cd e
    have h2 := line_second_deriv hvy_cd e
    have h3 := (hnx.2.add hny.2).const_mul M
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hdd_eq : deriv (deriv g) 0 =
      iteratedFDeriv ℝ 2 v x ![e, e] - iteratedFDeriv ℝ 2 v y ![e, e] - 4 * M := by
    rw [hderiv_ev.deriv_eq, hdd_val.deriv]
  linarith

private lemma ishii_lions_main_dir {v : ℝ^9 → ℝ} {x₀ x y : ℝ^9} {r L M : ℝ}
    (hr : 0 < r) (hvx_cd : ContDiffAt ℝ 2 v x) (hvy_cd : ContDiffAt ℝ 2 v y)
    (hx_lt : ‖x - x₀‖ < r) (hy_lt : ‖y - x₀‖ < r) (hne : x ≠ y)
    (hp_max : IsMaxOn (fun p : ℝ^9 × ℝ^9 =>
      v p.1 - v p.2 - L * (‖p.1 - p.2‖ - ‖p.1 - p.2‖ ^ 2 / (8 * r)) -
        M * (‖p.1 - x₀‖ ^ 2 + ‖p.2 - x₀‖ ^ 2))
      (Metric.closedBall x₀ r ×ˢ Metric.closedBall x₀ r) (x, y)) :
    let u₁ : ℝ^9 := ‖x - y‖⁻¹ • (x - y)
    iteratedFDeriv ℝ 2 v x ![u₁, u₁] - iteratedFDeriv ℝ 2 v y ![u₁, u₁] + L / r - 4 * M ≤ 0 := by
  intro u₁
  let Φ : ℝ^9 × ℝ^9 → ℝ := fun p =>
    v p.1 - v p.2 - L * (‖p.1 - p.2‖ - ‖p.1 - p.2‖ ^ 2 / (8 * r)) -
      M * (‖p.1 - x₀‖ ^ 2 + ‖p.2 - x₀‖ ^ 2)
  let d : ℝ := ‖x - y‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hu₁ : ‖u₁‖ = 1 := by
    dsimp [u₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), inv_mul_cancel₀ hd.ne']
  let g : ℝ → ℝ := fun t => Φ (x + t • u₁, y - t • u₁)
  have hmax_g : IsLocalMax g 0 := by
    have h1 : ContinuousAt (fun t : ℝ => ‖x + t • u₁ - x₀‖) 0 :=
      ((continuous_const.add (continuous_id.smul continuous_const)).sub
        continuous_const).norm.continuousAt
    have h2 : ContinuousAt (fun t : ℝ => ‖y - t • u₁ - x₀‖) 0 :=
      ((continuous_const.sub (continuous_id.smul continuous_const)).sub
        continuous_const).norm.continuousAt
    have hev1 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖x + t • u₁ - x₀‖ < r :=
      h1.tendsto.eventually (Iio_mem_nhds (by simpa using hx_lt))
    have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖y - t • u₁ - x₀‖ < r :=
      h2.tendsto.eventually (Iio_mem_nhds (by simpa using hy_lt))
    filter_upwards [hev1, hev2] with t ht1 ht2
    have hmem : (x + t • u₁, y - t • u₁) ∈ Metric.closedBall x₀ r ×ˢ Metric.closedBall x₀ r :=
      ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact ht1.le,
       by rw [Metric.mem_closedBall, dist_eq_norm]; exact ht2.le⟩
    have hle := hp_max hmem
    simpa only [g, Φ, Set.mem_ofPred_eq, zero_smul, add_zero, sub_zero] using hle
  let h₀ : ℝ → ℝ := fun t =>
    v (x + t • u₁) - v (y + t • (-u₁)) -
      L * ((d + 2 * t) - (d + 2 * t) ^ 2 / (8 * r)) -
      M * (‖x + t • u₁ - x₀‖ ^ 2 + ‖y + t • (-u₁) - x₀‖ ^ 2)
  have hg_ev : g =ᶠ[𝓝 0] h₀ := by
    have hsmall : ∀ᶠ t : ℝ in 𝓝 0, 0 < d + 2 * t := by
      have hc : ContinuousAt (fun t : ℝ => d + 2 * t) 0 := by fun_prop
      exact hc.tendsto.eventually (Ioi_mem_nhds (by simpa using hd))
    filter_upwards [hsmall] with t ht
    have hnorm : ‖(x + t • u₁) - (y - t • u₁)‖ = d + 2 * t := by
      have hvec : (x + t • u₁) - (y - t • u₁) = (d + 2 * t) • u₁ := by
        have hxy_eq : x - y = d • u₁ := by
          dsimp [u₁, d]
          rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
        calc (x + t • u₁) - (y - t • u₁)
            = (x - y) + (2 * t) • u₁ := by module
          _ = d • u₁ + (2 * t) • u₁ := by rw [hxy_eq]
          _ = (d + 2 * t) • u₁ := by rw [add_smul]
      rw [hvec, norm_smul, hu₁, mul_one, Real.norm_eq_abs, abs_of_pos ht]
    have hneg : y - t • u₁ = y + t • (-u₁) := by module
    dsimp [g, Φ, h₀]
    rw [hnorm, hneg]
  have hmax_h₀ : IsLocalMax h₀ 0 := hmax_g.congr hg_ev
  have hcont_h₀ : ContinuousAt h₀ 0 := by
    have hcx : ContinuousAt (fun t : ℝ => v (x + t • u₁)) 0 :=
      ContinuousAt.comp (f := fun t : ℝ => x + t • u₁) (g := v)
        (by simpa using hvx_cd.continuousAt)
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hcy : ContinuousAt (fun t : ℝ => v (y + t • (-u₁))) 0 :=
      ContinuousAt.comp (f := fun t : ℝ => y + t • (-u₁)) (g := v)
        (by simpa using hvy_cd.continuousAt)
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hcr : ContinuousAt (fun t : ℝ =>
        L * ((d + 2 * t) - (d + 2 * t) ^ 2 / (8 * r)) +
        M * (‖x + t • u₁ - x₀‖ ^ 2 + ‖y + t • (-u₁) - x₀‖ ^ 2)) 0 := by fun_prop
    have : h₀ = fun t => (v (x + t • u₁) - v (y + t • (-u₁))) -
        (L * ((d + 2 * t) - (d + 2 * t) ^ 2 / (8 * r)) +
          M * (‖x + t • u₁ - x₀‖ ^ 2 + ‖y + t • (-u₁) - x₀‖ ^ 2)) := by
      funext t; dsimp [h₀]; ring
    rw [this]
    exact (hcx.sub hcy).sub hcr
  have hdd_le : deriv (deriv h₀) 0 ≤ 0 := second_deriv_nonpos_of_isLocalMax hmax_h₀ hcont_h₀
  have hnx := norm_sq_line_deriv x x₀ u₁ hu₁
  have hny := norm_sq_line_deriv y x₀ (-u₁) (by rw [norm_neg]; exact hu₁)
  have hderiv_ev : (fun t => deriv h₀ t) =ᶠ[𝓝 0]
      (fun t => fderiv ℝ v (x + t • u₁) u₁ - fderiv ℝ v (y + t • (-u₁)) (-u₁) -
        L * (2 - (d + 2 * t) / (2 * r)) -
        M * ((2 * inner ℝ (x - x₀) u₁ + 2 * t) + (2 * inner ℝ (y - x₀) (-u₁) + 2 * t))) := by
    have hx_d : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ v (x + t • u₁) := by
      have hnh : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ v z :=
        (hvx_cd.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
      have hc : ContinuousAt (fun t : ℝ => x + t • u₁) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      exact hc.tendsto.eventually (by simpa using hnh)
    have hy_d : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ v (y + t • (-u₁)) := by
      have hnh : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ v z :=
        (hvy_cd.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
      have hc : ContinuousAt (fun t : ℝ => y + t • (-u₁)) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      exact hc.tendsto.eventually (by simpa using hnh)
    filter_upwards [hx_d, hy_d] with t hxd hyd
    have hlx : HasDerivAt (fun s : ℝ => x + s • u₁) u₁ t := by
      simpa using (((hasDerivAt_id t).smul_const u₁).const_add x)
    have hly : HasDerivAt (fun s : ℝ => y + s • (-u₁)) (-u₁) t := by
      simpa using (((hasDerivAt_id t).smul_const (-u₁)).const_add y)
    have hd1 : HasDerivAt (fun s => v (x + s • u₁)) (fderiv ℝ v (x + t • u₁) u₁) t :=
      hxd.hasFDerivAt.comp_hasDerivAt t hlx
    have hd2 : HasDerivAt (fun s => v (y + s • (-u₁))) (fderiv ℝ v (y + t • (-u₁)) (-u₁)) t :=
      hyd.hasFDerivAt.comp_hasDerivAt t hly
    have hd_lin : HasDerivAt (fun s : ℝ => d + 2 * s) 2 t := by
      simpa using (((hasDerivAt_id t).const_mul 2).const_add d)
    have hd_phi : HasDerivAt (fun s : ℝ => L * ((d + 2 * s) - (d + 2 * s) ^ 2 / (8 * r)))
        (L * (2 - (d + 2 * t) / (2 * r))) t := by
      have hsq : HasDerivAt (fun s : ℝ => (d + 2 * s) ^ 2) (2 * (d + 2 * t) * 2) t := by
        have hmul := hd_lin.mul hd_lin
        have hfun : ((fun s : ℝ => d + 2 * s) * fun s : ℝ => d + 2 * s) =
            (fun s : ℝ => (d + 2 * s) ^ 2) := by
          funext s; change (d + 2 * s) * (d + 2 * s) = (d + 2 * s) ^ 2; ring
        rw [hfun] at hmul
        exact hmul.congr_deriv (by ring)
      have hdiv := hsq.div_const (8 * r)
      have hsub := (hd_lin.sub hdiv).const_mul L
      apply hsub.congr_deriv
      field_simp [hr.ne']
      ring
    exact (((hd1.sub hd2).sub hd_phi).sub (((hnx.1 t).add (hny.1 t)).const_mul M)).deriv
  have hdd_val : HasDerivAt
      (fun t => fderiv ℝ v (x + t • u₁) u₁ - fderiv ℝ v (y + t • (-u₁)) (-u₁) -
        L * (2 - (d + 2 * t) / (2 * r)) -
        M * ((2 * inner ℝ (x - x₀) u₁ + 2 * t) + (2 * inner ℝ (y - x₀) (-u₁) + 2 * t)))
      (iteratedFDeriv ℝ 2 v x ![u₁, u₁] - iteratedFDeriv ℝ 2 v y ![u₁, u₁] + L / r - 4 * M)
      0 := by
    have h1 := line_second_deriv hvx_cd u₁
    have h2 := line_second_deriv_neg hvy_cd u₁
    have hphi2 : HasDerivAt (fun t : ℝ => L * (2 - (d + 2 * t) / (2 * r))) (-L / r) 0 := by
      have hl : HasDerivAt (fun t : ℝ => d + 2 * t) 2 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add d)
      have hsub := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub (hl.div_const (2 * r))).const_mul L
      apply hsub.congr_deriv
      field_simp [hr.ne']
      ring
    have h3 := (hnx.2.add hny.2).const_mul M
    exact (((h1.sub h2).sub hphi2).sub h3).congr_deriv (by ring)
  have hdd_eq : deriv (deriv h₀) 0 =
      iteratedFDeriv ℝ 2 v x ![u₁, u₁] - iteratedFDeriv ℝ 2 v y ![u₁, u₁] + L / r - 4 * M := by
    rw [hderiv_ev.deriv_eq, hdd_val.deriv]
  linarith

private lemma ishii_lions_one_sided {v : ℝ^9 → ℝ} {x₀ : ℝ^9} {r B A : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hv : ContDiffOn ℝ 2 v (Metric.ball x₀ (2 * r)))
    (hbnd : ∀ x ∈ Metric.ball x₀ (2 * r), |v x| ≤ B)
    (hlap : ∀ x ∈ Metric.ball x₀ (2 * r), |(Δ v) x| ≤ A) :
    ∀ y ∈ Metric.closedBall x₀ r, v x₀ - v y ≤ lipConst r B A * ‖x₀ - y‖ := by
  let M : ℝ := (2 * B + 1) / r ^ 2
  let L : ℝ := r * (36 * M + 2 * A + 1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  let Φ : ℝ^9 × ℝ^9 → ℝ := fun p =>
    v p.1 - v p.2 - L * (‖p.1 - p.2‖ - ‖p.1 - p.2‖ ^ 2 / (8 * r)) -
      M * (‖p.1 - x₀‖ ^ 2 + ‖p.2 - x₀‖ ^ 2)
  let K : Set (ℝ^9 × ℝ^9) := Metric.closedBall x₀ r ×ˢ Metric.closedBall x₀ r
  have hK_sub : ∀ p ∈ K, p.1 ∈ Metric.ball x₀ (2 * r) ∧ p.2 ∈ Metric.ball x₀ (2 * r) := by
    intro p hp
    have h1 : ‖p.1 - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.1
    have h2 : ‖p.2 - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.2
    exact ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith,
           by rw [Metric.mem_ball, dist_eq_norm]; linarith⟩
  have hK_comp : IsCompact K := (isCompact_closedBall x₀ r).prod (isCompact_closedBall x₀ r)
  have hK_ne : K.Nonempty := ⟨(x₀, x₀), Metric.mem_closedBall_self hr.le, Metric.mem_closedBall_self hr.le⟩
  have hv_cont : ContinuousOn v (Metric.closedBall x₀ r) :=
    hv.continuousOn.mono fun z hz => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
  have hΦ_cont : ContinuousOn Φ K := by
    have h1 : ContinuousOn (fun p : ℝ^9 × ℝ^9 => v p.1) K :=
      hv_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)
    have h2 : ContinuousOn (fun p : ℝ^9 × ℝ^9 => v p.2) K :=
      hv_cont.comp continuous_snd.continuousOn (fun p hp => hp.2)
    have h3 : ContinuousOn (fun p : ℝ^9 × ℝ^9 =>
        L * (‖p.1 - p.2‖ - ‖p.1 - p.2‖ ^ 2 / (8 * r)) +
          M * (‖p.1 - x₀‖ ^ 2 + ‖p.2 - x₀‖ ^ 2)) K := by
      fun_prop
    have hsub : Φ = fun p => (v p.1 - v p.2) -
        (L * (‖p.1 - p.2‖ - ‖p.1 - p.2‖ ^ 2 / (8 * r)) +
          M * (‖p.1 - x₀‖ ^ 2 + ‖p.2 - x₀‖ ^ 2)) := by
      funext p; dsimp [Φ]; ring
    rw [hsub]
    exact (h1.sub h2).sub h3
  have hΦ_nonpos : ∀ p ∈ K, Φ p ≤ 0 := by
    obtain ⟨p, hpK, hp_max⟩ := hK_comp.exists_isMaxOn hK_ne hΦ_cont
    intro q hq
    refine (hp_max hq).trans ?_
    by_contra! hpos
    rcases p with ⟨x, y⟩
    have hx_ball : ‖x - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hpK.1
    have hy_ball : ‖y - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hpK.2
    have hxy_le : ‖x - y‖ ≤ 2 * r := by
      have htri : x - y = (x - x₀) - (y - x₀) := by abel
      rw [htri]
      linarith [norm_sub_le (x - x₀) (y - x₀)]
    have hphi_nonneg : 0 ≤ ‖x - y‖ - ‖x - y‖ ^ 2 / (8 * r) := by
      have h1 : ‖x - y‖ ^ 2 ≤ 2 * r * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
      have h2 : ‖x - y‖ ^ 2 / (8 * r) ≤ ‖x - y‖ / 4 := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 8 * r) (by norm_num : (0 : ℝ) < 4)]
        linarith
      linarith [norm_nonneg (x - y)]
    have hvx : |v x| ≤ B := hbnd x (hK_sub (x, y) hpK).1
    have hvy : |v y| ≤ B := hbnd y (hK_sub (x, y) hpK).2
    have hvdiff : v x - v y ≤ 2 * B := by linarith [(abs_le.mp hvx).2, (abs_le.mp hvy).1]
    have hx_lt : ‖x - x₀‖ < r := by
      by_contra! hge
      have hsq : r ^ 2 ≤ ‖x - x₀‖ ^ 2 := by nlinarith
      have hpen : 2 * B + 1 ≤ M * (‖x - x₀‖ ^ 2 + ‖y - x₀‖ ^ 2) := by
        have hMr : M * r ^ 2 = 2 * B + 1 := div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')
        nlinarith [sq_nonneg ‖y - x₀‖]
      dsimp [Φ] at hpos
      nlinarith [mul_nonneg hL.le hphi_nonneg]
    have hy_lt : ‖y - x₀‖ < r := by
      by_contra! hge
      have hsq : r ^ 2 ≤ ‖y - x₀‖ ^ 2 := by nlinarith
      have hpen : 2 * B + 1 ≤ M * (‖x - x₀‖ ^ 2 + ‖y - x₀‖ ^ 2) := by
        have hMr : M * r ^ 2 = 2 * B + 1 := div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')
        nlinarith [sq_nonneg ‖x - x₀‖]
      dsimp [Φ] at hpos
      nlinarith [mul_nonneg hL.le hphi_nonneg]
    have hne : x ≠ y := by
      intro heq
      subst heq
      dsimp [Φ] at hpos
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, mul_zero, zero_sub] at hpos
      nlinarith [sq_nonneg ‖x - x₀‖]
    let d : ℝ := ‖x - y‖
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let u₁ : ℝ^9 := d⁻¹ • (x - y)
    have hu₁ : ‖u₁‖ = 1 := by
      dsimp [u₁]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), inv_mul_cancel₀ hd.ne']
    obtain ⟨b, hb0⟩ := exists_orthonormalBasis_first u₁ hu₁
    have hvx_cd : ContDiffAt ℝ 2 v x :=
      hv.contDiffAt (Metric.isOpen_ball.mem_nhds (hK_sub (x, y) hpK).1)
    have hvy_cd : ContDiffAt ℝ 2 v y :=
      hv.contDiffAt (Metric.isOpen_ball.mem_nhds (hK_sub (x, y) hpK).2)
    have h_other : ∀ i : Fin 9, i ≠ 0 →
        iteratedFDeriv ℝ 2 v x ![b i, b i] - iteratedFDeriv ℝ 2 v y ![b i, b i] - 4 * M ≤ 0 :=
      fun i _ => ishii_lions_other_dir hvx_cd hvy_cd hx_lt hy_lt (b.orthonormal.norm_eq_one i) hp_max
    have h_zero :
        iteratedFDeriv ℝ 2 v x ![b 0, b 0] - iteratedFDeriv ℝ 2 v y ![b 0, b 0] +
          L / r - 4 * M ≤ 0 := by
      rw [hb0]
      exact ishii_lions_main_dir hr hvx_cd hvy_cd hx_lt hy_lt hne hp_max
    have hsum : (∑ i : Fin 9,
        (iteratedFDeriv ℝ 2 v x ![b i, b i] - iteratedFDeriv ℝ 2 v y ![b i, b i] - 4 * M)) +
        L / r ≤ 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun i : Fin 9 => iteratedFDeriv ℝ 2 v x ![b i, b i] -
          iteratedFDeriv ℝ 2 v y ![b i, b i] - 4 * M)
        (Finset.mem_univ (0 : Fin 9))
      have herase : ∑ i ∈ Finset.univ.erase (0 : Fin 9),
          (iteratedFDeriv ℝ 2 v x ![b i, b i] - iteratedFDeriv ℝ 2 v y ![b i, b i] - 4 * M) ≤ 0 :=
        Finset.sum_nonpos fun i hi => h_other i (Finset.ne_of_mem_erase hi)
      linarith
    have hLx : (Δ v) x = ∑ i : Fin 9, iteratedFDeriv ℝ 2 v x ![b i, b i] :=
      congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis v b) x
    have hLy : (Δ v) y = ∑ i : Fin 9, iteratedFDeriv ℝ 2 v y ![b i, b i] :=
      congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis v b) y
    have hsum_simp : (∑ i : Fin 9,
        (iteratedFDeriv ℝ 2 v x ![b i, b i] - iteratedFDeriv ℝ 2 v y ![b i, b i] - 4 * M)) =
        (Δ v) x - (Δ v) y - 36 * M := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]
      rw [hLx, hLy]
      ring
    rw [hsum_simp] at hsum
    have hlapx := hlap x (hK_sub (x, y) hpK).1
    have hlapy := hlap y (hK_sub (x, y) hpK).2
    have hLr : L / r = 36 * M + 2 * A + 1 := mul_div_cancel_left₀ _ hr.ne'
    linarith [(abs_le.mp hlapx).1, (abs_le.mp hlapy).2]
  intro y hy
  have hle := hΦ_nonpos (x₀, y) ⟨Metric.mem_closedBall_self hr.le, hy⟩
  dsimp [Φ] at hle
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add] at hle
  have hy_norm : ‖y - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hsym : ‖y - x₀‖ = ‖x₀ - y‖ := norm_sub_rev y x₀
  have hsq_le : ‖y - x₀‖ ^ 2 ≤ r * ‖x₀ - y‖ := by
    rw [hsym] at hy_norm ⊢
    nlinarith [norm_nonneg (x₀ - y)]
  have hnonneg : 0 ≤ ‖x₀ - y‖ ^ 2 / (8 * r) := by positivity
  change v x₀ - v y ≤ (L + M * r) * ‖x₀ - y‖
  nlinarith [mul_nonneg hL.le hnonneg, mul_le_mul_of_nonneg_left hsq_le hM.le]

private lemma ishii_lions_lip {v : ℝ^9 → ℝ} {x₀ : ℝ^9} {r B A : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hv : ContDiffOn ℝ 2 v (Metric.ball x₀ (2 * r)))
    (hbnd : ∀ x ∈ Metric.ball x₀ (2 * r), |v x| ≤ B)
    (hlap : ∀ x ∈ Metric.ball x₀ (2 * r), |(Δ v) x| ≤ A) :
    ∀ y ∈ Metric.closedBall x₀ r, |v x₀ - v y| ≤ lipConst r B A * ‖x₀ - y‖ := by
  intro y hy
  have h1 := ishii_lions_one_sided hr hB hA hv hbnd hlap y hy
  have hneg_lap : ∀ x ∈ Metric.ball x₀ (2 * r), |(Δ (-v)) x| ≤ A := by
    intro x hx
    have hcd : ContDiffAt ℝ 2 v x := hv.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    have hne : (Δ (-v)) x = -((Δ v) x) := by
      have hsm := laplacian_smul (-1 : ℝ) hcd
      have hfun : (-1 : ℝ) • v = -v := by funext z; simp
      rw [hfun] at hsm
      simpa using hsm
    rw [hne, abs_neg]
    exact hlap x hx
  have h2 := ishii_lions_one_sided hr hB hA hv.neg
    (fun x hx => by simpa using hbnd x hx) hneg_lap y hy
  exact abs_le.mpr ⟨by linarith [show (-v) x₀ - (-v) y = -(v x₀ - v y) by simp; ring], h1⟩

end IshiiLions

section DiagonalAndAssembly

private lemma exists_diag_subseq {I : Type*} [Countable I] [Nonempty I]
    (a : ℕ → I → ℝ) (B : ℝ) (hB : ∀ i : I, ∀ k : ℕ, |a k i| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : I, ∃ L : ℝ, Tendsto (fun k => a (φ k) i) atTop (𝓝 L) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat I
  have step : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ m : ℕ,
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ L : ℝ, Tendsto (fun k => a (ψ (σ k)) (e m)) atTop (𝓝 L) := by
    intro ψ _ m
    have hmem : ∀ k : ℕ, a (ψ k) (e m) ∈ Set.Icc (-B) B := fun k => abs_le.mp (hB (e m) (ψ k))
    obtain ⟨L, _, τ, hτ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨τ, hτ, L, hlim⟩
  let nextFn : ℕ → (ℕ → ℕ) → (ℕ → ℕ) := fun m ψ =>
    if h : StrictMono ψ then ψ ∘ Classical.choose (step ψ h m) else ψ
  let seq : ℕ → (ℕ → ℕ) := fun m => Nat.rec id nextFn m
  have hseq_mono : ∀ m : ℕ, StrictMono (seq m) := by
    intro m
    induction m with
    | zero => exact strictMono_id
    | succ m ih =>
      show StrictMono (nextFn m (seq m))
      dsimp [nextFn]
      rw [dif_pos ih]
      exact ih.comp (Classical.choose_spec (step (seq m) ih m)).1
  have hseq_sub : ∀ m d : ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧ seq (m + d) = seq m ∘ τ := by
    intro m d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨τ, hτ, heq⟩ := ih
      have hm := hseq_mono (m + d)
      let σ := Classical.choose (step (seq (m + d)) hm (m + d))
      have hσ : StrictMono σ := (Classical.choose_spec (step (seq (m + d)) hm (m + d))).1
      refine ⟨τ ∘ σ, hτ.comp hσ, ?_⟩
      change nextFn (m + d) (seq (m + d)) = seq m ∘ (τ ∘ σ)
      dsimp [nextFn]
      rw [dif_pos hm]
      change seq (m + d) ∘ σ = seq m ∘ (τ ∘ σ)
      rw [heq]
      rfl
  have hseq_conv : ∀ m : ℕ, ∃ L : ℝ, Tendsto (fun k => a (seq (m + 1) k) (e m)) atTop (𝓝 L) := by
    intro m
    have hm := hseq_mono m
    have hspec := Classical.choose_spec (step (seq m) hm m)
    refine ⟨Classical.choose hspec.2, ?_⟩
    have hfun : seq (m + 1) = seq m ∘ Classical.choose (step (seq m) hm m) := by
      change nextFn m (seq m) = _
      dsimp [nextFn]
      rw [dif_pos hm]
    rw [hfun]
    exact Classical.choose_spec hspec.2
  let φ : ℕ → ℕ := fun k => seq k k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    obtain ⟨τ, hτ, heq⟩ := hseq_sub k 1
    have hlt : k < τ (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self k) (hτ.id_le (k + 1))
    dsimp [φ]
    rw [heq]
    exact hseq_mono k hlt
  refine ⟨φ, hφ_mono, fun i => ?_⟩
  obtain ⟨m, rfl⟩ := he i
  obtain ⟨L, hL⟩ := hseq_conv m
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hL ε hε
  refine ⟨max K (m + 1), fun k hk => ?_⟩
  have hkm : m + 1 ≤ k := le_trans (le_max_right K (m + 1)) hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  obtain ⟨τ, hτ, heq⟩ := hseq_sub (m + 1) d
  have hj : K ≤ τ (m + 1 + d) :=
    le_trans (le_trans (le_max_left K (m + 1)) hk) (hτ.id_le (m + 1 + d))
  have hφeq : φ (m + 1 + d) = seq (m + 1) (τ (m + 1 + d)) := by
    dsimp [φ]
    rw [heq]
    rfl
  rw [hφeq]
  exact hK (τ (m + 1 + d)) hj

private lemma clm_eq_sum_coords (T : ℝ^9 →L[ℝ] ℝ) :
    T = ∑ i : Fin 9, (T (EuclideanSpace.basisFun (Fin 9) ℝ i)) •
      (PiLp.proj 2 (fun _ : Fin 9 => ℝ) i) := by
  ext v
  let b := EuclideanSpace.basisFun (Fin 9) ℝ
  have hv : v = ∑ i : Fin 9, v i • b i := by
    ext j
    simp [b, EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, mul_comm]
  rfl

private lemma clm_norm_le_sum_coords (T : ℝ^9 →L[ℝ] ℝ) :
    ‖T‖ ≤ ∑ i : Fin 9, |T (EuclideanSpace.basisFun (Fin 9) ℝ i)| := by
  conv_lhs => rw [clm_eq_sum_coords T]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  have hproj : ‖(PiLp.proj (2 : ENNReal) (fun _ : Fin 9 => ℝ) i : ℝ^9 →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simpa [PiLp.proj_apply] using PiLp.norm_apply_le (p := (2 : ENNReal)) v i
  nlinarith [abs_nonneg (T (EuclideanSpace.basisFun (Fin 9) ℝ i))]

private lemma assemble_contDiffOn_and_laplacian {ρ : ℝ}
    (u : ℝ^9 → ℝ) (g : Fin 9 → ℝ^9 → ℝ) (h : Fin 9 → Fin 9 → ℝ^9 → ℝ)
    (hh_cont : ∀ i j : Fin 9, ContinuousOn (h i j) (Metric.ball 0 ρ))
    (hu_fd : ∀ x ∈ Metric.ball (0 : ℝ^9) ρ, HasFDerivAt u
      (∑ i : Fin 9, (g i x) • (PiLp.proj (2 : ENNReal) (fun _ : Fin 9 => ℝ) i) : ℝ^9 →L[ℝ] ℝ) x)
    (hg_fd : ∀ i : Fin 9, ∀ x ∈ Metric.ball (0 : ℝ^9) ρ, HasFDerivAt (g i)
      (∑ j : Fin 9, (h i j x) • (PiLp.proj (2 : ENNReal) (fun _ : Fin 9 => ℝ) j) : ℝ^9 →L[ℝ] ℝ) x) :
    ContDiffOn ℝ 2 u (Metric.ball 0 ρ) ∧
      ∀ x ∈ Metric.ball (0 : ℝ^9) ρ, (Δ u) x = ∑ i : Fin 9, h i i x := by
  let b := EuclideanSpace.basisFun (Fin 9) ℝ
  let DF : ℝ^9 → (ℝ^9 →L[ℝ] ℝ) := fun x =>
    ∑ i : Fin 9, (g i x) • (PiLp.proj 2 (fun _ : Fin 9 => ℝ) i)
  let Dg : Fin 9 → ℝ^9 → (ℝ^9 →L[ℝ] ℝ) := fun i x =>
    ∑ j : Fin 9, (h i j x) • (PiLp.proj 2 (fun _ : Fin 9 => ℝ) j)
  have hg_cd1 : ∀ i : Fin 9, ContDiffOn ℝ 1 (g i) (Metric.ball 0 ρ) := by
    intro i
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun x hx => (hg_fd i x hx).differentiableAt.differentiableWithinAt,
      fun h0 => by simp at h0, ?_⟩
    have hDg_cd0 : ContDiffOn ℝ 0 (Dg i) (Metric.ball 0 ρ) :=
      ContDiffOn.sum fun j _ => (contDiffOn_zero.mpr (hh_cont i j)).smul contDiffOn_const
    exact hDg_cd0.congr fun x hx => (hg_fd i x hx).fderiv
  have hDF_cd1 : ContDiffOn ℝ 1 DF (Metric.ball 0 ρ) :=
    ContDiffOn.sum fun i _ => (hg_cd1 i).smul contDiffOn_const
  have hu_cd2 : ContDiffOn ℝ 2 u (Metric.ball 0 ρ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun x hx => (hu_fd x hx).differentiableAt.differentiableWithinAt,
      fun h0 => by simp at h0, hDF_cd1.congr fun x hx => (hu_fd x hx).fderiv⟩
  refine ⟨hu_cd2, fun x hx => ?_⟩
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u b) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hfderiv_ev : fderiv ℝ u =ᶠ[𝓝 x] DF := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact (hu_fd y hy).fderiv
  rw [hfderiv_ev.fderiv_eq]
  have hDF_diff : HasFDerivAt DF (fderiv ℝ DF x) x :=
    ((hDF_cd1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hclm := hDF_diff.clm_apply (hasFDerivAt_const (b i) x)
  have heq_gi : (fun y : ℝ^9 => DF y (b i)) = g i := by
    funext y
    simp [DF, b, EuclideanSpace.single]
  rw [heq_gi] at hclm
  have huniq := hclm.unique (hg_fd i x hx)
  have hval := congrArg (fun L : ℝ^9 →L[ℝ] ℝ => L (b i)) huniq
  simpa [ContinuousLinearMap.flip_apply, b, EuclideanSpace.single] using hval

private abbrev Comp := Unit ⊕ Fin 9 ⊕ (Fin 9 × Fin 9)

private lemma exists_unif_subseq_on_closedBall {ρ B_all K_all : ℝ} (hρ_pos : 0 < ρ)
    (hK_pos : 0 ≤ K_all) (F : ℕ → Comp → ℝ^9 → ℝ)
    (hF_unif : ∀ k : ℕ, ∀ c : Comp, ∀ x ∈ Metric.closedBall (0 : ℝ^9) ρ,
      |F k c x| ≤ B_all ∧
      ∀ y ∈ Metric.closedBall (0 : ℝ^9) ρ, |F k c x - F k c y| ≤ K_all * ‖x - y‖) :
    ∃ (φ : ℕ → ℕ) (G : Comp → ℝ^9 → ℝ),
      StrictMono φ ∧
      (∀ c : Comp, ∀ x ∈ Metric.closedBall (0 : ℝ^9) ρ,
        Tendsto (fun k => F (φ k) c x) atTop (𝓝 (G c x))) ∧
      (∀ c : Comp, ContinuousOn (G c) (Metric.ball 0 ρ)) ∧
      (∀ c : Comp, TendstoUniformlyOn (fun k => F (φ k) c) (G c) atTop
        (Metric.closedBall 0 ρ)) := by
  let Kset : Set (ℝ^9) := Metric.closedBall (0 : ℝ^9) ρ
  have : Nonempty Kset := ⟨⟨0, Metric.mem_closedBall_self hρ_pos.le⟩⟩
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq Kset
  have hB_diag : ∀ p : Comp × ℕ, ∀ k : ℕ, |F k p.1 (q p.2).1| ≤ B_all :=
    fun ⟨c, n⟩ k => (hF_unif k c (q n).1 (q n).2).1
  obtain ⟨φ, hφ_mono, hφ_conv⟩ :=
    exists_diag_subseq (fun k (p : Comp × ℕ) => F k p.1 (q p.2).1) B_all hB_diag
  have hconv_all : ∀ c : Comp, ∀ x ∈ Kset, ∃ L : ℝ,
      Tendsto (fun k => F (φ k) c x) atTop (𝓝 L) := by
    intro c x hx
    suffices hC : CauchySeq (fun k => F (φ k) c x) from cauchySeq_tendsto_of_complete hC
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (4 * (K_all + 1))
    have hδ : 0 < δ := div_pos hε (by linarith)
    obtain ⟨y, hy_range, hn⟩ :=
      Metric.mem_closure_iff.mp (hq_dense.closure_eq ▸ Set.mem_univ (⟨x, hx⟩ : Kset)) δ hδ
    obtain ⟨n, rfl⟩ := hy_range
    have hxn : ‖x - (q n).1‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using hn
    obtain ⟨L, hL⟩ := hφ_conv (c, n)
    have hC_n : CauchySeq (fun k => F (φ k) c (q n).1) := hL.cauchySeq
    rw [Metric.cauchySeq_iff] at hC_n
    obtain ⟨N₁, hN₁⟩ := hC_n (ε / 2) (half_pos hε)
    refine ⟨N₁, fun j hj l hl => ?_⟩
    have hlj := (hF_unif (φ j) c x hx).2 (q n).1 (q n).2
    have hll := (hF_unif (φ l) c x hx).2 (q n).1 (q n).2
    have hmid := hN₁ j hj l hl
    rw [Real.dist_eq] at hmid ⊢
    have hKδ : K_all * ‖x - (q n).1‖ < ε / 4 := by
      have h1 : K_all * ‖x - (q n).1‖ < (K_all + 1) * δ := by nlinarith [norm_nonneg (x - (q n).1)]
      have h2 : (K_all + 1) * δ = ε / 4 := by
        dsimp [δ]; field_simp [show K_all + 1 ≠ 0 by linarith]
      linarith
    have hll' : |F (φ l) c (q n).1 - F (φ l) c x| ≤ K_all * ‖x - (q n).1‖ := by
      rwa [abs_sub_comm]
    have hsplit : F (φ j) c x - F (φ l) c x =
        ((F (φ j) c x - F (φ j) c (q n).1) + (F (φ j) c (q n).1 - F (φ l) c (q n).1)) +
          (F (φ l) c (q n).1 - F (φ l) c x) := by ring
    rw [hsplit]
    have htri1 := abs_add_le
      ((F (φ j) c x - F (φ j) c (q n).1) + (F (φ j) c (q n).1 - F (φ l) c (q n).1))
      (F (φ l) c (q n).1 - F (φ l) c x)
    have htri2 := abs_add_le
      (F (φ j) c x - F (φ j) c (q n).1)
      (F (φ j) c (q n).1 - F (φ l) c (q n).1)
    linarith
  classical
  let G : Comp → ℝ^9 → ℝ := fun c x =>
    if hx : x ∈ Kset then Classical.choose (hconv_all c x hx) else 0
  have hG_conv : ∀ c : Comp, ∀ x ∈ Kset, Tendsto (fun k => F (φ k) c x) atTop (𝓝 (G c x)) := by
    intro c x hx
    dsimp [G]
    rw [dif_pos hx]
    exact Classical.choose_spec (hconv_all c x hx)
  have hG_lip : ∀ c : Comp, ∀ x ∈ Kset, ∀ y ∈ Kset, |G c x - G c y| ≤ K_all * ‖x - y‖ := by
    intro c x hx y hy
    refine le_of_tendsto ((hG_conv c x hx).sub (hG_conv c y hy)).abs ?_
    exact Eventually.of_forall fun k => (hF_unif (φ k) c x hx).2 y hy
  have hG_cont : ∀ c : Comp, ContinuousOn (G c) (Metric.ball 0 ρ) := by
    intro c
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (K_all + 1), div_pos hε (by linarith), fun y hy hxy => ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hxy
    have hlip := hG_lip c y (Metric.ball_subset_closedBall hy) x (Metric.ball_subset_closedBall hx)
    calc |G c y - G c x| ≤ K_all * ‖y - x‖ := hlip
      _ < (K_all + 1) * (ε / (K_all + 1)) := by nlinarith [norm_nonneg (y - x)]
      _ = ε := by field_simp [show K_all + 1 ≠ 0 by linarith]
  have hG_unif : ∀ c : Comp, TendstoUniformlyOn (fun k => F (φ k) c) (G c) atTop Kset := by
    intro c
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let δ : ℝ := ε / (4 * (K_all + 1))
    have hδ : 0 < δ := div_pos hε (by linarith)
    have hcov : Kset ⊆ ⋃ x ∈ Kset, Metric.ball x δ :=
      fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self hδ)
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (isCompact_closedBall (0 : ℝ^9) ρ).elim_finite_subcover_image
      (fun x _ => Metric.isOpen_ball) hcov
    have hfin : ∀ᶠ k in atTop, ∀ z ∈ s, |F (φ k) c z - G c z| < ε / 2 := by
      have h1 : ∀ z ∈ s, ∀ᶠ k in atTop, |F (φ k) c z - G c z| < ε / 2 := fun z hz => by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hG_conv c z (hs_sub hz)) (ε / 2) (half_pos hε)
        filter_upwards [eventually_ge_atTop N] with k hk
        simpa [Real.dist_eq] using hN k hk
      have hall := (Filter.eventually_all_finset hs_fin.toFinset).mpr fun z hz =>
        h1 z (hs_fin.mem_toFinset.mp hz)
      filter_upwards [hall] with k hk z hz
      exact hk z (hs_fin.mem_toFinset.mpr hz)
    filter_upwards [hfin] with k hk_fin x hx
    obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.mp (hs_cov hx)
    have hzx : ‖z - x‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hxz
    have hF_lip := (hF_unif (φ k) c z (hs_sub hzs)).2 x hx
    have hG_l := hG_lip c x hx z (hs_sub hzs)
    have hmid := hk_fin z hzs
    have hKδ : K_all * ‖z - x‖ < ε / 4 := by
      have h1 : K_all * ‖z - x‖ < (K_all + 1) * δ := by nlinarith [norm_nonneg (z - x)]
      have h2 : (K_all + 1) * δ = ε / 4 := by
        dsimp [δ]; field_simp [show K_all + 1 ≠ 0 by linarith]
      linarith
    have hF_lip' : |F (φ k) c x - F (φ k) c z| ≤ K_all * ‖z - x‖ := by rwa [abs_sub_comm]
    have hG_l' : |G c z - G c x| ≤ K_all * ‖z - x‖ := by
      rw [abs_sub_comm, norm_sub_rev z x]
      exact hG_l
    rw [Real.dist_eq, abs_sub_comm]
    have hsplit : F (φ k) c x - G c x =
        ((F (φ k) c x - F (φ k) c z) + (F (φ k) c z - G c z)) + (G c z - G c x) := by ring
    rw [hsplit]
    have htri1 := abs_add_le
      ((F (φ k) c x - F (φ k) c z) + (F (φ k) c z - G c z)) (G c z - G c x)
    have htri2 := abs_add_le (F (φ k) c x - F (φ k) c z) (F (φ k) c z - G c z)
    linarith
  exact ⟨φ, G, hφ_mono, hG_conv, hG_cont, hG_unif⟩

end DiagonalAndAssembly

section SmoothBootstrapAndMain

private lemma infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp

private lemma laplacian_const_add_at (c : ℝ) {z : ℝ^9 → ℝ} {x : ℝ^9} (hz : ContDiffAt ℝ 2 z x) :
    (Δ (fun y => c + z y)) x = (Δ z) x := by
  rw [laplacian_eq_sum_pderivE (contDiffAt_const.add hz), laplacian_eq_sum_pderivE hz]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hev : pderivE i (fun y => c + z y) =ᶠ[𝓝 x] pderivE i z := by
    filter_upwards [(hz.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)] with y hy
    rw [pderivE_add (differentiableAt_const c) hy, pderivE_const, zero_add]
  simp only [pderivE, hev.fderiv_eq]

private lemma laplacian_const_sub_at (c : ℝ) {z : ℝ^9 → ℝ} {x : ℝ^9} (hz : ContDiffAt ℝ 2 z x) :
    (Δ (fun y => c - z y)) x = -((Δ z) x) := by
  rw [laplacian_eq_sum_pderivE (contDiffAt_const.sub hz), laplacian_eq_sum_pderivE hz,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hev : pderivE i (fun y => c - z y) =ᶠ[𝓝 x] fun y => -(pderivE i z y) := by
    filter_upwards [(hz.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)] with y hy
    rw [pderivE_sub (differentiableAt_const c) hy, pderivE_const, zero_sub]
  change fderiv ℝ (pderivE i (fun y => c - z y)) x (eBasis i) = -(fderiv ℝ (pderivE i z) x (eBasis i))
  rw [hev.fderiv_eq]
  have hfun : (fun y => -pderivE i z y) = -(pderivE i z) := rfl
  rw [hfun, fderiv_neg, neg_apply]

private lemma laplacian_sub_smooth {u v : ℝ^9 → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (x : ℝ^9) : (Δ (fun y => u y - v y)) x = (Δ u) x - (Δ v) x := by
  rw [laplacian_eq_sum_pderivE ((hu.sub hv).contDiffAt.of_le two_le_infty),
    laplacian_eq_sum_pderivE (hu.contDiffAt.of_le two_le_infty),
    laplacian_eq_sum_pderivE (hv.contDiffAt.of_le two_le_infty), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : pderivE i (fun y => u y - v y) = fun y => pderivE i u y - pderivE i v y := by
    funext y
    exact pderivE_sub (hu.differentiable infty_ne_zero).differentiableAt
      (hv.differentiable infty_ne_zero).differentiableAt i
  rw [heq]
  exact pderivE_sub ((contDiff_pderivE hu i).differentiable infty_ne_zero).differentiableAt
    ((contDiff_pderivE hv i).differentiable infty_ne_zero).differentiableAt i

private lemma ball_sup_bound {R M : ℝ} (hR : 0 < R) {z : ℝ^9 → ℝ}
    (hz_reg : ContDiffOn ℝ 2 z (Metric.ball 0 R))
    (hz_cont : ContinuousOn z (Metric.closedBall 0 R))
    (hz_pde : ∀ x : ℝ^9, ‖x‖ < R → |-(Δ z) x + 2 * z x| ≤ 2 * M)
    (hz_bdry : ∀ x : ℝ^9, ‖x‖ = R → |z x| ≤ M) :
    ∀ x : ℝ^9, ‖x‖ ≤ R → |z x| ≤ M := by
  have h1 : ∀ x : ℝ^9, ‖x‖ ≤ R → 0 ≤ M - z x := by
    refine ball_max_principle_screened hR (contDiffOn_const.sub hz_reg)
      (continuousOn_const.sub hz_cont) (fun x hx => ?_) (fun x hx => ?_)
    · have hcd : ContDiffAt ℝ 2 z x :=
        hz_reg.contDiffAt (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right]))
      rw [laplacian_const_sub_at M hcd]
      have hp := (abs_le.mp (hz_pde x hx)).2
      linarith
    · linarith [(abs_le.mp (hz_bdry x hx)).2]
  have h2 : ∀ x : ℝ^9, ‖x‖ ≤ R → 0 ≤ M + z x := by
    refine ball_max_principle_screened hR (contDiffOn_const.add hz_reg)
      (continuousOn_const.add hz_cont) (fun x hx => ?_) (fun x hx => ?_)
    · have hcd : ContDiffAt ℝ 2 z x :=
        hz_reg.contDiffAt (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right]))
      rw [laplacian_const_add_at M hcd]
      have hp := (abs_le.mp (hz_pde x hx)).1
      linarith
    · linarith [(abs_le.mp (hz_bdry x hx)).1]
  intro x hx
  exact abs_le.mpr ⟨by linarith [h2 x hx], by linarith [h1 x hx]⟩

private lemma pderivE_abs_le_of_lip {v : ℝ^9 → ℝ} {x : ℝ^9} {r L : ℝ}
    (hr : 0 < r) (hv : DifferentiableAt ℝ v x)
    (hlip : ∀ y ∈ Metric.closedBall x r, |v x - v y| ≤ L * ‖x - y‖) (i : Fin 9) :
    |pderivE i v x| ≤ L := by
  have hline : HasDerivAt (fun t : ℝ => v (x + t • eBasis i)) (pderivE i v x) 0 :=
    hasDerivAt_line_of_hasFDerivAt hv.hasFDerivAt (eBasis i)
  have htend := hline.tendsto_slope_zero_right.abs
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have hmem : x + t • eBasis i ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      eBasis_norm, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2.le
  have hbound := hlip (x + t • eBasis i) hmem
  have hnorm : ‖x - (x + t • eBasis i)‖ = t := by
    rw [show x - (x + t • eBasis i) = (-t) • eBasis i by module, norm_smul,
      eBasis_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos ht.1]
  rw [hnorm] at hbound
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht.1,
    abs_sub_comm (v (x + t • eBasis i))]
  calc t⁻¹ * |v x - v (x + t • eBasis i)| ≤ t⁻¹ * (L * t) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr ht.1.le)
    _ = L := by field_simp [ht.1.ne']

private lemma pderivE_screened_pde {u P : ℝ^9 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hpde : ∀ x : ℝ^9, -(Δ u) x + 2 * u x = P x) (i : Fin 9) (x : ℝ^9) :
    -(Δ (pderivE i u)) x + 2 * pderivE i u x = pderivE i P x := by
  have hΔu_cd : ContDiff ℝ ∞ (Δ u) := by
    have heq : Δ u = fun y => ∑ m : Fin 9, pderivE m (pderivE m u) y :=
      funext fun y => laplacian_eq_sum_pderivE (hu.contDiffAt.of_le two_le_infty)
    rw [heq]
    exact ContDiff.sum fun m _ => contDiff_pderivE (contDiff_pderivE hu m) m
  have hfun : P = fun y => -(Δ u) y + 2 * u y := funext fun y => (hpde y).symm
  rw [hfun]
  have hneg_diff : DifferentiableAt ℝ (fun y => -(Δ u) y) x :=
    (hΔu_cd.differentiable infty_ne_zero).differentiableAt.neg
  have hmul_diff : DifferentiableAt ℝ (fun y => 2 * u y) x :=
    (hu.differentiable infty_ne_zero).differentiableAt.const_mul 2
  rw [pderivE_add hneg_diff hmul_diff, pderivE_smul 2 (hu.differentiable infty_ne_zero).differentiableAt]
  have hneg_pd : pderivE i (fun y => -(Δ u) y) x = -(pderivE i (Δ u) x) := by
    simp only [pderivE]
    change fderiv ℝ (-(Δ u)) x (eBasis i) = _
    rw [fderiv_neg, neg_apply]
  rw [hneg_pd, laplacian_pderivE hu i x]

private lemma pderivE_comp_smul (θ : ℝ) {f : ℝ^9 → ℝ} {x : ℝ^9}
    (hf : DifferentiableAt ℝ f (θ • x)) (i : Fin 9) :
    pderivE i (fun y => f (θ • y)) x = θ * pderivE i f (θ • x) := by
  have hsm : HasFDerivAt (fun y : ℝ^9 => θ • y) (θ • ContinuousLinearMap.id ℝ (ℝ^9)) x :=
    (hasFDerivAt_id x).const_smul θ
  have hcomp := hf.hasFDerivAt.comp x hsm
  have hfun : (f ∘ fun y : ℝ^9 => θ • y) = fun y => f (θ • y) := rfl
  rw [hfun] at hcomp
  simp only [pderivE, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

private lemma pderivE2_comp_smul (θ : ℝ) {f : ℝ^9 → ℝ} {x : ℝ^9}
    (hf : ContDiffAt ℝ 2 f (θ • x)) (i j : Fin 9) :
    pderivE j (pderivE i (fun y => f (θ • y))) x = θ ^ 2 * pderivE j (pderivE i f) (θ • x) := by
  have hsm_cont : ContinuousAt (fun y : ℝ^9 => θ • y) x :=
    (continuous_const_smul θ).continuousAt
  have hev : pderivE i (fun y => f (θ • y)) =ᶠ[𝓝 x] fun y => θ * pderivE i f (θ • y) := by
    have hnh : ∀ᶠ z in 𝓝 (θ • x), DifferentiableAt ℝ f z :=
      (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
    filter_upwards [hsm_cont.tendsto.eventually hnh] with y hy
    exact pderivE_comp_smul θ hy i
  have hpi_diff : DifferentiableAt ℝ (pderivE i f) (θ • x) :=
    (contDiffAt_pderivE (n := 1) hf i).differentiableAt one_ne_zero
  have hcomp_diff : DifferentiableAt ℝ (fun y => pderivE i f (θ • y)) x :=
    hpi_diff.comp x ((hasFDerivAt_id x).const_smul θ).differentiableAt
  calc pderivE j (pderivE i (fun y => f (θ • y))) x
      = pderivE j (fun y => θ * pderivE i f (θ • y)) x := by simp only [pderivE, hev.fderiv_eq]
    _ = θ * pderivE j (fun y => pderivE i f (θ • y)) x := pderivE_smul θ hcomp_diff j
    _ = θ * (θ * pderivE j (pderivE i f) (θ • x)) := by rw [pderivE_comp_smul θ hpi_diff j]
    _ = θ ^ 2 * pderivE j (pderivE i f) (θ • x) := by ring

private lemma smooth_three_stage_bounds {ρ r B₀ A₀ A₁ A₂ : ℝ}
    (_hρ : 0 < ρ) (hr : 0 < r) (hB₀ : 0 ≤ B₀) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    {u P : ℝ^9 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hpde : ∀ x : ℝ^9, -(Δ u) x + 2 * u x = P x)
    (hu_bd : ∀ x : ℝ^9, ‖x‖ < ρ + 6 * r → |u x| ≤ B₀)
    (hP0 : ∀ x : ℝ^9, ‖x‖ < ρ + 6 * r → |P x| ≤ A₀)
    (hP1 : ∀ i : Fin 9, ∀ x : ℝ^9, ‖x‖ < ρ + 6 * r → |pderivE i P x| ≤ A₁)
    (hP2 : ∀ i j : Fin 9, ∀ x : ℝ^9, ‖x‖ < ρ + 6 * r → |pderivE j (pderivE i P) x| ≤ A₂) :
    let L₁ := lipConst r B₀ (2 * B₀ + A₀)
    let L₂ := lipConst r L₁ (2 * L₁ + A₁)
    let L₃ := lipConst r L₂ (2 * L₂ + A₂)
    let B_all := max B₀ (max L₁ L₂)
    let K_all := max (max L₁ (max L₂ L₃)) (2 * B_all / r)
    ∀ c : Comp, ∀ x ∈ Metric.closedBall (0 : ℝ^9) ρ,
      let val : Comp → ℝ^9 → ℝ := fun c z =>
        match c with
        | Sum.inl () => u z
        | Sum.inr (Sum.inl i) => pderivE i u z
        | Sum.inr (Sum.inr (i, j)) => pderivE j (pderivE i u) z
      |val c x| ≤ B_all ∧
        ∀ y ∈ Metric.closedBall (0 : ℝ^9) ρ, |val c x - val c y| ≤ K_all * ‖x - y‖ := by
  intro L₁ L₂ L₃ B_all K_all
  have hL₁_nn : 0 ≤ L₁ := lipConst_nonneg hr hB₀ (by linarith)
  have hL₂_nn : 0 ≤ L₂ := lipConst_nonneg hr hL₁_nn (by linarith)
  have hB_nn : 0 ≤ B_all := le_trans hB₀ (le_max_left _ _)
  have hball_sub : ∀ {s : ℝ} {x₀ y : ℝ^9}, ‖x₀‖ < s → y ∈ Metric.ball x₀ (2 * r) →
      ‖y‖ < s + 2 * r := by
    intro s x₀ y hx₀ hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have htri : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (y - x₀) x₀
    linarith
  have hball_sub_le : ∀ {s : ℝ} {x₀ y : ℝ^9}, ‖x₀‖ ≤ s → y ∈ Metric.ball x₀ (2 * r) →
      ‖y‖ < s + 2 * r := by
    intro s x₀ y hx₀ hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have htri : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (y - x₀) x₀
    linarith
  -- Stage 1: u Lipschitz on ball(0, ρ + 4r) ⇒ |pderivE i u| ≤ L₁ on ball(0, ρ + 4r)
  have h1_lip : ∀ x : ℝ^9, ‖x‖ < ρ + 4 * r → ∀ y ∈ Metric.closedBall x r,
      |u x - u y| ≤ L₁ * ‖x - y‖ := by
    intro x hx
    refine ishii_lions_lip hr hB₀ (by linarith) ((hu.of_le two_le_infty).contDiffOn)
      (fun z hz => hu_bd z (by linarith [hball_sub hx hz])) (fun z hz => ?_)
    have hz6 : ‖z‖ < ρ + 6 * r := by linarith [hball_sub hx hz]
    have hΔ : (Δ u) z = 2 * u z - P z := by linarith [hpde z]
    rw [hΔ]
    have htri := abs_sub (2 * u z) (P z)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith [hu_bd z hz6, hP0 z hz6]
  have hd1_bd : ∀ i : Fin 9, ∀ x : ℝ^9, ‖x‖ < ρ + 4 * r → |pderivE i u x| ≤ L₁ := fun i x hx =>
    pderivE_abs_le_of_lip hr (hu.differentiable infty_ne_zero).differentiableAt (h1_lip x hx) i
  -- Stage 2: pderivE i u Lipschitz on ball(0, ρ + 2r) ⇒ |pderivE j (pderivE i u)| ≤ L₂ on ball(0, ρ + 2r)
  have h2_lip : ∀ i : Fin 9, ∀ x : ℝ^9, ‖x‖ < ρ + 2 * r → ∀ y ∈ Metric.closedBall x r,
      |pderivE i u x - pderivE i u y| ≤ L₂ * ‖x - y‖ := by
    intro i x hx
    have hpi_cd : ContDiff ℝ ∞ (pderivE i u) := contDiff_pderivE hu i
    refine ishii_lions_lip hr hL₁_nn (by linarith) ((hpi_cd.of_le two_le_infty).contDiffOn)
      (fun z hz => hd1_bd i z (by linarith [hball_sub hx hz])) (fun z hz => ?_)
    have hz4 : ‖z‖ < ρ + 4 * r := by linarith [hball_sub hx hz]
    have hz6 : ‖z‖ < ρ + 6 * r := by linarith
    have hΔ : (Δ (pderivE i u)) z = 2 * pderivE i u z - pderivE i P z := by
      linarith [pderivE_screened_pde hu hpde i z]
    rw [hΔ]
    have htri := abs_sub (2 * pderivE i u z) (pderivE i P z)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith [hd1_bd i z hz4, hP1 i z hz6]
  have hd2_bd : ∀ i j : Fin 9, ∀ x : ℝ^9, ‖x‖ < ρ + 2 * r →
      |pderivE j (pderivE i u) x| ≤ L₂ := fun i j x hx =>
    pderivE_abs_le_of_lip hr ((contDiff_pderivE hu i).differentiable infty_ne_zero).differentiableAt
      (h2_lip i x hx) j
  -- Stage 3: pderivE j (pderivE i u) Lipschitz on closedBall(0, ρ)
  have h3_lip : ∀ i j : Fin 9, ∀ x : ℝ^9, ‖x‖ ≤ ρ → ∀ y ∈ Metric.closedBall x r,
      |pderivE j (pderivE i u) x - pderivE j (pderivE i u) y| ≤ L₃ * ‖x - y‖ := by
    intro i j x hx
    have hpi_cd : ContDiff ℝ ∞ (pderivE i u) := contDiff_pderivE hu i
    have hpij_cd : ContDiff ℝ ∞ (pderivE j (pderivE i u)) := contDiff_pderivE hpi_cd j
    refine ishii_lions_lip hr hL₂_nn (by linarith) ((hpij_cd.of_le two_le_infty).contDiffOn)
      (fun z hz => hd2_bd i j z (hball_sub_le hx hz)) (fun z hz => ?_)
    have hz2 : ‖z‖ < ρ + 2 * r := hball_sub_le hx hz
    have hz6 : ‖z‖ < ρ + 6 * r := by linarith
    have hpde2 := pderivE_screened_pde hpi_cd (pderivE_screened_pde hu hpde i) j z
    have hΔ : (Δ (pderivE j (pderivE i u))) z =
        2 * pderivE j (pderivE i u) z - pderivE j (pderivE i P) z := by linarith
    rw [hΔ]
    have htri := abs_sub (2 * pderivE j (pderivE i u) z) (pderivE j (pderivE i P) z)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith [hd2_bd i j z hz2, hP2 i j z hz6]
  -- Assemble global bounds on closedBall 0 ρ
  intro c x hx val
  have h_bd : ∀ z ∈ Metric.closedBall (0 : ℝ^9) ρ, |val c z| ≤ B_all := by
    intro z hz
    have hz_le : ‖z‖ ≤ ρ := by rwa [Metric.mem_closedBall, dist_zero_right] at hz
    rcases c with ⟨⟩ | i | ⟨i, j⟩
    · exact (hu_bd z (by linarith)).trans (le_max_left _ _)
    · exact (hd1_bd i z (by linarith)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hd2_bd i j z (by linarith)).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨h_bd x hx, fun y hy => ?_⟩
  have hx_le : ‖x‖ ≤ ρ := by rwa [Metric.mem_closedBall, dist_zero_right] at hx
  by_cases hdist : ‖y - x‖ ≤ r
  · have hy_mem : y ∈ Metric.closedBall x r := by rwa [Metric.mem_closedBall, dist_eq_norm]
    rcases c with ⟨⟩ | i | ⟨i, j⟩
    · exact (h1_lip x (by linarith) y hy_mem).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg _))
    · exact (h2_lip i x (by linarith) y hy_mem).trans
        (mul_le_mul_of_nonneg_right
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) (norm_nonneg _))
    · exact (h3_lip i j x hx_le y hy_mem).trans
        (mul_le_mul_of_nonneg_right
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) (norm_nonneg _))
  · push Not at hdist
    have hxy : r < ‖x - y‖ := by rwa [norm_sub_rev]
    have h1 : |val c x - val c y| ≤ 2 * B_all :=
      (abs_sub _ _).trans (by linarith [h_bd x hx, h_bd y hy])
    have h2 : 2 * B_all ≤ (2 * B_all / r) * ‖x - y‖ := by
      have hmul : (2 * B_all / r) * r = 2 * B_all := div_mul_cancel₀ _ hr.ne'
      nlinarith [div_nonneg (by linarith : 0 ≤ 2 * B_all) hr.le]
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

private lemma h1_local_reg_and_pde {R ρ B₀ A₀ A₁ A₂ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < R)
    (hB₀ : 0 ≤ B₀) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    {u_seq P_seq : ℕ → ℝ^9 → ℝ} {u f : ℝ^9 → ℝ}
    (hu_cd : ∀ n : ℕ, ContDiff ℝ ∞ (u_seq n))
    (h_pde : ∀ n : ℕ, ∀ x : ℝ^9, -(Δ (u_seq n)) x + 2 * u_seq n x = P_seq n x)
    (hu_bd : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < R → |u_seq n x| ≤ B₀)
    (hP0 : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < ρ + 6 * ((R - ρ) / 7) → |P_seq n x| ≤ A₀)
    (hP1 : ∀ n : ℕ, ∀ i : Fin 9, ∀ x : ℝ^9, ‖x‖ < ρ + 6 * ((R - ρ) / 7) →
      |pderivE i (P_seq n) x| ≤ A₁)
    (hP2 : ∀ n : ℕ, ∀ i j : Fin 9, ∀ x : ℝ^9, ‖x‖ < ρ + 6 * ((R - ρ) / 7) →
      |pderivE j (pderivE i (P_seq n)) x| ≤ A₂)
    (hu_lim : ∀ x : ℝ^9, ‖x‖ < R → Tendsto (fun n => u_seq n x) atTop (𝓝 (u x)))
    (hP_lim : ∀ x : ℝ^9, ‖x‖ < R → Tendsto (fun n => P_seq n x) atTop (𝓝 (f x))) :
    ContDiffOn ℝ 2 u (Metric.ball 0 ρ) ∧
      ∀ x ∈ Metric.ball (0 : ℝ^9) ρ, -(Δ u) x + 2 * u x = f x := by
  let r : ℝ := (R - ρ) / 7
  have hr : 0 < r := by dsimp [r]; linarith
  have hρ6R : ρ + 6 * r < R := by dsimp [r]; linarith
  let b := EuclideanSpace.basisFun (Fin 9) ℝ
  let L₁ : ℝ := lipConst r B₀ (2 * B₀ + A₀)
  let L₂ : ℝ := lipConst r L₁ (2 * L₁ + A₁)
  let L₃ : ℝ := lipConst r L₂ (2 * L₂ + A₂)
  let B_all : ℝ := max B₀ (max L₁ L₂)
  let K_all : ℝ := max (max L₁ (max L₂ L₃)) (2 * B_all / r)
  have hB_pos : 0 ≤ B_all := le_trans hB₀ (le_max_left _ _)
  have hK_pos : 0 ≤ K_all := le_trans (div_nonneg (by linarith) hr.le) (le_max_right _ _)
  let F : ℕ → Comp → ℝ^9 → ℝ := fun k c x =>
    match c with
    | Sum.inl () => u_seq k x
    | Sum.inr (Sum.inl i) => pderivE i (u_seq k) x
    | Sum.inr (Sum.inr (i, j)) => pderivE j (pderivE i (u_seq k)) x
  have hF_unif : ∀ k : ℕ, ∀ c : Comp, ∀ x ∈ Metric.closedBall (0 : ℝ^9) ρ,
      |F k c x| ≤ B_all ∧
      ∀ y ∈ Metric.closedBall (0 : ℝ^9) ρ, |F k c x - F k c y| ≤ K_all * ‖x - y‖ := by
    intro k c x hx
    exact smooth_three_stage_bounds hρ_pos hr hB₀ hA₀ hA₁ hA₂ (hu_cd k) (h_pde k)
      (fun z hz => hu_bd k z (by linarith)) (hP0 k) (hP1 k) (hP2 k) c x hx
  obtain ⟨φ, G, hφ_mono, hG_conv, hG_cont, hG_unif⟩ :=
    exists_unif_subseq_on_closedBall hρ_pos hK_pos F hF_unif
  let Kset : Set (ℝ^9) := Metric.closedBall (0 : ℝ^9) ρ
  have hu_eq_G : ∀ x ∈ Kset, G (Sum.inl ()) x = u x := by
    intro x hx
    have hxR : ‖x‖ < R := by rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith
    exact tendsto_nhds_unique (hG_conv (Sum.inl ()) x hx)
      ((hu_lim x hxR).comp hφ_mono.tendsto_atTop)
  let g1 : Fin 9 → ℝ^9 → ℝ := fun i x => G (Sum.inr (Sum.inl i)) x
  let DF : ℝ^9 → (ℝ^9 →L[ℝ] ℝ) := fun x =>
    ∑ i : Fin 9, (g1 i x) • (PiLp.proj 2 (fun _ : Fin 9 => ℝ) i)
  let Dg : Fin 9 → ℝ^9 → (ℝ^9 →L[ℝ] ℝ) := fun i x =>
    ∑ j : Fin 9, (G (Sum.inr (Sum.inr (i, j))) x) • (PiLp.proj 2 (fun _ : Fin 9 => ℝ) j)
  have hDF_unif : TendstoUniformlyOn (fun k => fderiv ℝ (u_seq (φ k))) DF atTop
      (Metric.ball 0 ρ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hcomp : ∀ i : Fin 9, ∀ᶠ k in atTop, ∀ x ∈ Kset,
        |F (φ k) (Sum.inr (Sum.inl i)) x - G (Sum.inr (Sum.inl i)) x| < ε / 9 := fun i => by
      have h := Metric.tendstoUniformlyOn_iff.mp (hG_unif (Sum.inr (Sum.inl i)))
        (ε / 9) (by positivity)
      filter_upwards [h] with k hk x hx
      simpa [Real.dist_eq, abs_sub_comm] using hk x hx
    filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun i _ => hcomp i] with k hk x hx
    have hx_cl : x ∈ Kset := Metric.ball_subset_closedBall hx
    rw [dist_eq_norm, norm_sub_rev]
    have hle := clm_norm_le_sum_coords (fderiv ℝ (u_seq (φ k)) x - DF x)
    have hterm : ∀ i : Fin 9,
        |(fderiv ℝ (u_seq (φ k)) x - DF x) (EuclideanSpace.basisFun (Fin 9) ℝ i)| =
        |F (φ k) (Sum.inr (Sum.inl i)) x - G (Sum.inr (Sum.inl i)) x| := by
      intro i
      have hDFi : DF x (b i) = G (Sum.inr (Sum.inl i)) x := by
        simp [DF, g1, b, EuclideanSpace.single]
      change |(fderiv ℝ (u_seq (φ k)) x) (b i) - DF x (b i)| = _
      rw [hDFi]; rfl
    have hle' : ‖fderiv ℝ (u_seq (φ k)) x - DF x‖ ≤
        ∑ i : Fin 9, |F (φ k) (Sum.inr (Sum.inl i)) x - G (Sum.inr (Sum.inl i)) x| :=
      hle.trans_eq (Finset.sum_congr rfl fun i _ => hterm i)
    calc ‖fderiv ℝ (u_seq (φ k)) x - DF x‖
        ≤ ∑ i : Fin 9, |F (φ k) (Sum.inr (Sum.inl i)) x - G (Sum.inr (Sum.inl i)) x| := hle'
      _ < ∑ _i : Fin 9, (ε / 9) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i hi => hk i hi x hx_cl
      _ = ε := by simp; ring
  have hDg_unif : ∀ i : Fin 9,
      TendstoUniformlyOn (fun k => fderiv ℝ (pderivE i (u_seq (φ k))))
        (Dg i) atTop (Metric.ball 0 ρ) := by
    intro i
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hcomp : ∀ j : Fin 9, ∀ᶠ k in atTop, ∀ x ∈ Kset,
        |F (φ k) (Sum.inr (Sum.inr (i, j))) x - G (Sum.inr (Sum.inr (i, j))) x| < ε / 9 := fun j => by
      have h := Metric.tendstoUniformlyOn_iff.mp (hG_unif (Sum.inr (Sum.inr (i, j))))
        (ε / 9) (by positivity)
      filter_upwards [h] with k hk x hx
      simpa [Real.dist_eq, abs_sub_comm] using hk x hx
    filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun j _ => hcomp j] with k hk x hx
    have hx_cl : x ∈ Kset := Metric.ball_subset_closedBall hx
    rw [dist_eq_norm, norm_sub_rev]
    have hle := clm_norm_le_sum_coords (fderiv ℝ (pderivE i (u_seq (φ k))) x - Dg i x)
    have hterm : ∀ j : Fin 9,
        |(fderiv ℝ (pderivE i (u_seq (φ k))) x - Dg i x) (EuclideanSpace.basisFun (Fin 9) ℝ j)| =
        |F (φ k) (Sum.inr (Sum.inr (i, j))) x - G (Sum.inr (Sum.inr (i, j))) x| := by
      intro j
      have hDgj : Dg i x (b j) = G (Sum.inr (Sum.inr (i, j))) x := by
        simp [Dg, b, EuclideanSpace.single]
      change |(fderiv ℝ (pderivE i (u_seq (φ k))) x) (b j) - Dg i x (b j)| = _
      rw [hDgj]; rfl
    have hle' : ‖fderiv ℝ (pderivE i (u_seq (φ k))) x - Dg i x‖ ≤
        ∑ j : Fin 9, |F (φ k) (Sum.inr (Sum.inr (i, j))) x - G (Sum.inr (Sum.inr (i, j))) x| :=
      hle.trans_eq (Finset.sum_congr rfl fun j _ => hterm j)
    calc ‖fderiv ℝ (pderivE i (u_seq (φ k))) x - Dg i x‖
        ≤ ∑ j : Fin 9, |F (φ k) (Sum.inr (Sum.inr (i, j))) x - G (Sum.inr (Sum.inr (i, j))) x| := hle'
      _ < ∑ _j : Fin 9, (ε / 9) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j hj => hk j hj x hx_cl
      _ = ε := by simp; ring
  have hu_fderiv : ∀ x ∈ Metric.ball (0 : ℝ^9) ρ, HasFDerivAt u (DF x) x := by
    intro x hx
    refine hasFDerivAt_of_tendstoUniformlyOn (f := fun k => u_seq (φ k))
      Metric.isOpen_ball hDF_unif ?_ ?_ hx
    · intro k z _
      exact ((hu_cd (φ k)).differentiable infty_ne_zero).differentiableAt.hasFDerivAt
    · intro z hz
      have hzK : z ∈ Kset := Metric.ball_subset_closedBall hz
      rw [← hu_eq_G z hzK]
      exact hG_conv (Sum.inl ()) z hzK
  have hg_fderiv : ∀ i : Fin 9, ∀ x ∈ Metric.ball (0 : ℝ^9) ρ, HasFDerivAt (g1 i) (Dg i x) x := by
    intro i x hx
    refine hasFDerivAt_of_tendstoUniformlyOn (f := fun k => pderivE i (u_seq (φ k)))
      Metric.isOpen_ball (hDg_unif i) ?_ ?_ hx
    · intro k z _
      exact ((contDiff_pderivE (hu_cd (φ k)) i).differentiable infty_ne_zero).differentiableAt.hasFDerivAt
    · intro z hz
      exact hG_conv (Sum.inr (Sum.inl i)) z (Metric.ball_subset_closedBall hz)
  obtain ⟨hu_cd2, hΔu⟩ := assemble_contDiffOn_and_laplacian u g1
    (fun i j x => G (Sum.inr (Sum.inr (i, j))) x)
    (fun i j => hG_cont (Sum.inr (Sum.inr (i, j)))) hu_fderiv hg_fderiv
  refine ⟨hu_cd2, fun x hx => ?_⟩
  have hxK : x ∈ Kset := Metric.ball_subset_closedBall hx
  have hxR : ‖x‖ < R := by rw [Metric.mem_ball, dist_zero_right] at hx; linarith
  have hΔ_eq : ∀ k : ℕ,
      -(∑ i : Fin 9, F (φ k) (Sum.inr (Sum.inr (i, i))) x) + 2 * u_seq (φ k) x = P_seq (φ k) x := by
    intro k
    have hΔk : (Δ (u_seq (φ k))) x = ∑ i : Fin 9, F (φ k) (Sum.inr (Sum.inr (i, i))) x :=
      laplacian_eq_sum_pderivE ((hu_cd (φ k)).contDiffAt.of_le two_le_infty)
    rw [← hΔk]
    exact h_pde (φ k) x
  have hlim_lhs : Tendsto (fun k =>
      -(∑ i : Fin 9, F (φ k) (Sum.inr (Sum.inr (i, i))) x) + 2 * u_seq (φ k) x)
      atTop (𝓝 (-(∑ i : Fin 9, G (Sum.inr (Sum.inr (i, i))) x) + 2 * u x)) := by
    have h1 : Tendsto (fun k => ∑ i : Fin 9, F (φ k) (Sum.inr (Sum.inr (i, i))) x)
        atTop (𝓝 (∑ i : Fin 9, G (Sum.inr (Sum.inr (i, i))) x)) :=
      tendsto_finsetSum _ fun i _ => hG_conv (Sum.inr (Sum.inr (i, i))) x hxK
    have h2 : Tendsto (fun k => u_seq (φ k) x) atTop (𝓝 (u x)) :=
      (hu_lim x hxR).comp hφ_mono.tendsto_atTop
    exact h1.neg.add (h2.const_mul 2)
  have hlim_rhs : Tendsto (fun k =>
      -(∑ i : Fin 9, F (φ k) (Sum.inr (Sum.inr (i, i))) x) + 2 * u_seq (φ k) x)
      atTop (𝓝 (f x)) :=
    ((hP_lim x hxR).comp hφ_mono.tendsto_atTop).congr fun k => (hΔ_eq k).symm
  rw [hΔu x hx]
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private theorem h1_proof : OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H2_R1.H1 := by
  intro R hR g f hg hf_reg hf_cont
  let θ : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hθ_pos : ∀ n : ℕ, 0 < θ n := by
    intro n; dsimp [θ]
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hθ_lt_one : ∀ n : ℕ, θ n < 1 := by
    intro n; dsimp [θ]
    have : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
    linarith
  let fs : ℕ → ℝ^9 → ℝ := fun n x => f (θ n • x)
  have hfs_reg : ∀ n : ℕ, ContDiffOn ℝ 2 (fs n) (Metric.ball 0 (R / θ n)) := by
    intro n
    have hmaps : MapsTo (fun x : ℝ^9 => θ n • x) (Metric.ball 0 (R / θ n)) (Metric.ball 0 R) := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hθ_pos n)]
      have := mul_lt_mul_of_pos_left hx (hθ_pos n)
      rwa [mul_div_cancel₀ _ (hθ_pos n).ne'] at this
    exact hf_reg.comp (contDiff_id.const_smul (θ n)).contDiffOn hmaps
  have hR_lt_div : ∀ n : ℕ, R < R / θ n := fun n => by
    rw [lt_div_iff₀ (hθ_pos n)]
    nlinarith [hθ_lt_one n]
  have hQ_ex : ∀ n : ℕ, ∃ Q : MvPolynomial (Fin 9) ℝ, ∀ x ∈ Metric.closedBall (0 : ℝ^9) R,
      |evalE Q x - g x| < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨Q, hQ⟩ := exists_poly_approx_C2 hR (by linarith : R < R + 1)
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) (hg.contDiffOn)
    exact ⟨Q, fun x hx => (hQ x hx).1⟩
  have hP_ex : ∀ n : ℕ, ∃ P : MvPolynomial (Fin 9) ℝ, ∀ x ∈ Metric.closedBall (0 : ℝ^9) R,
      |evalE P x - fs n x| < 1 / ((n : ℝ) + 1) ∧
      (∀ i : Fin 9, |pderivE i (evalE P) x - pderivE i (fs n) x| < 1 / ((n : ℝ) + 1)) ∧
      (∀ i j : Fin 9, |pderivE j (pderivE i (evalE P)) x - pderivE j (pderivE i (fs n)) x| <
        1 / ((n : ℝ) + 1)) := fun n =>
    exists_poly_approx_C2 hR (hR_lt_div n) (by positivity) (hfs_reg n)
  classical
  let Q : ℕ → MvPolynomial (Fin 9) ℝ := fun n => Classical.choose (hQ_ex n)
  have hQ_spec : ∀ n : ℕ, ∀ x ∈ Metric.closedBall (0 : ℝ^9) R,
      |evalE (Q n) x - g x| < 1 / ((n : ℝ) + 1) := fun n => Classical.choose_spec (hQ_ex n)
  let P : ℕ → MvPolynomial (Fin 9) ℝ := fun n => Classical.choose (hP_ex n)
  have hP_spec : ∀ n : ℕ, ∀ x ∈ Metric.closedBall (0 : ℝ^9) R,
      |evalE (P n) x - fs n x| < 1 / ((n : ℝ) + 1) ∧
      (∀ i : Fin 9, |pderivE i (evalE (P n)) x - pderivE i (fs n) x| < 1 / ((n : ℝ) + 1)) ∧
      (∀ i j : Fin 9, |pderivE j (pderivE i (evalE (P n))) x - pderivE j (pderivE i (fs n)) x| <
        1 / ((n : ℝ) + 1)) := fun n => Classical.choose_spec (hP_ex n)
  have hu_ex : ∀ n : ℕ, ∃ u : ℝ^9 → ℝ, ContDiff ℝ ∞ u ∧
      (∀ x : ℝ^9, -(Δ u) x + 2 * u x = evalE (P n) x) ∧
      (∀ x : ℝ^9, ‖x‖ = R → u x = evalE (Q n) x) := fun n =>
    poly_dirichlet_solver R (Q n) (P n)
  let u_seq : ℕ → ℝ^9 → ℝ := fun n => Classical.choose (hu_ex n)
  have hu_cd : ∀ n : ℕ, ContDiff ℝ ∞ (u_seq n) := fun n => (Classical.choose_spec (hu_ex n)).1
  have hu_pde : ∀ n : ℕ, ∀ x : ℝ^9, -(Δ (u_seq n)) x + 2 * u_seq n x = evalE (P n) x :=
    fun n => (Classical.choose_spec (hu_ex n)).2.1
  have hu_bdry : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ = R → u_seq n x = evalE (Q n) x :=
    fun n => (Classical.choose_spec (hu_ex n)).2.2
  -- Uniform convergence of evalE (Q n) → g and evalE (P n) → f on closedBall 0 R
  have hQ_unif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Metric.closedBall (0 : ℝ^9) R,
      |evalE (Q n) x - g x| < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn x hx => (hQ_spec n x hx).trans ?_⟩
    have hn_cast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have : 1 / ε < (n : ℝ) + 1 := by linarith
    have hmul := mul_lt_mul_of_pos_right this hε
    rw [div_mul_cancel₀ _ hε.ne', mul_comm] at hmul
    exact hmul
  have hP_unif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Metric.closedBall (0 : ℝ^9) R,
      |evalE (P n) x - f x| < ε := by
    intro ε hε
    have hf_uc : UniformContinuousOn f (Metric.closedBall 0 R) :=
      (isCompact_closedBall (0 : ℝ^9) R).uniformContinuousOn_of_continuous hf_cont
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hf_uc (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / ε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (R / δ)
    refine ⟨max N₁ N₂, fun n hn x hx => ?_⟩
    have hn1 : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
    have hn2 : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
    have hx_le : ‖x‖ ≤ R := by rwa [Metric.mem_closedBall, dist_zero_right] at hx
    have hθx_mem : θ n • x ∈ Metric.closedBall (0 : ℝ^9) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hθ_pos n)]
      nlinarith [hθ_lt_one n, norm_nonneg x]
    have hdist : dist (θ n • x) x < δ := by
      rw [dist_eq_norm, show θ n • x - x = (-(1 / ((n : ℝ) + 2))) • x by dsimp [θ]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < (1 : ℝ) / ((n : ℝ) + 2))]
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : (1 : ℝ) / ((n : ℝ) + 2) * ‖x‖ ≤ R / ((n : ℝ) + 2) := by
        rw [div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right hx_le hpos.le
      have h2 : R / ((n : ℝ) + 2) < δ := by
        rw [div_lt_iff₀ hpos]
        have hlt : R / δ < (n : ℝ) + 2 := by linarith
        have hmul := mul_lt_mul_of_pos_right hlt hδ
        rw [div_mul_cancel₀ _ hδ.ne', mul_comm] at hmul
        exact hmul
      linarith
    have hfs_diff : |fs n x - f x| < ε / 2 := by
      simpa [Real.dist_eq, fs] using huc (θ n • x) hθx_mem x hx hdist
    have hP_diff : |evalE (P n) x - fs n x| < ε / 2 := by
      refine (hP_spec n x hx).1.trans ?_
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) (by norm_num : (0 : ℝ) < 2)]
      have hlt : 2 / ε < (n : ℝ) + 1 := by linarith
      have hmul := mul_lt_mul_of_pos_right hlt hε
      rw [div_mul_cancel₀ _ hε.ne'] at hmul
      linarith
    have hsplit : evalE (P n) x - f x = (evalE (P n) x - fs n x) + (fs n x - f x) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans_lt (by linarith)
  -- Uniform Cauchy of u_seq on closedBall 0 R via maximum principle
  have hu_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x : ℝ^9, ‖x‖ ≤ R →
      |u_seq m x - u_seq n x| ≤ ε := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hQ_unif (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hP_unif ε hε
    refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
    have hm1 : N₁ ≤ m := le_trans (le_max_left _ _) hm
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hm2 : N₂ ≤ m := le_trans (le_max_right _ _) hm
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
    refine ball_sup_bound hR (z := fun x => u_seq m x - u_seq n x)
      (((hu_cd m).sub (hu_cd n)).of_le two_le_infty).contDiffOn
      (((hu_cd m).sub (hu_cd n)).continuous).continuousOn (fun x hx => ?_) (fun x hx => ?_)
    · have hx_cl : x ∈ Metric.closedBall (0 : ℝ^9) R := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      rw [laplacian_sub_smooth (hu_cd m) (hu_cd n) x]
      have heq : -((Δ (u_seq m)) x - (Δ (u_seq n)) x) + 2 * (u_seq m x - u_seq n x) =
          (evalE (P m) x - f x) + (f x - evalE (P n) x) := by
        linarith [hu_pde m x, hu_pde n x]
      rw [heq]
      have htri := abs_add_le (evalE (P m) x - f x) (f x - evalE (P n) x)
      rw [abs_sub_comm (f x)] at htri
      linarith [hN₂ m hm2 x hx_cl, hN₂ n hn2 x hx_cl]
    · have hx_cl : x ∈ Metric.closedBall (0 : ℝ^9) R := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      rw [hu_bdry m x hx, hu_bdry n x hx]
      have hsplit : evalE (Q m) x - evalE (Q n) x =
          (evalE (Q m) x - g x) + (g x - evalE (Q n) x) := by ring
      rw [hsplit]
      have htri := abs_add_le (evalE (Q m) x - g x) (g x - evalE (Q n) x)
      rw [abs_sub_comm (g x)] at htri
      linarith [hN₁ m hm1 x hx_cl, hN₁ n hn1 x hx_cl]
  -- Extract uniform limit u on closedBall 0 R
  have hu_conv_ex : ∀ x ∈ Metric.closedBall (0 : ℝ^9) R,
      ∃ L : ℝ, Tendsto (fun n => u_seq n x) atTop (𝓝 L) := by
    intro x hx
    have hx_le : ‖x‖ ≤ R := by rwa [Metric.mem_closedBall, dist_zero_right] at hx
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨N, hN⟩ := hu_cauchy (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    exact (hN m hm n hn x hx_le).trans_lt (half_lt_self hε)
  let u : ℝ^9 → ℝ := fun x =>
    if hx : x ∈ Metric.closedBall (0 : ℝ^9) R then Classical.choose (hu_conv_ex x hx) else 0
  have hu_lim_cl : ∀ x ∈ Metric.closedBall (0 : ℝ^9) R,
      Tendsto (fun n => u_seq n x) atTop (𝓝 (u x)) := by
    intro x hx
    dsimp [u]; rw [dif_pos hx]
    exact Classical.choose_spec (hu_conv_ex x hx)
  have hu_unif : TendstoUniformlyOn u_seq u atTop (Metric.closedBall 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu_cauchy (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with m hm x hx
    have hx_le : ‖x‖ ≤ R := by rwa [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Real.dist_eq, abs_sub_comm]
    have hle : |u_seq m x - u x| ≤ ε / 2 := by
      refine le_of_tendsto ((tendsto_const_nhds.sub (hu_lim_cl x hx)).abs) ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      exact hN m hm n hn x hx_le
    linarith
  have hu_cont : ContinuousOn u (Metric.closedBall 0 R) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hu_unif (ε / 3) (by positivity))
    obtain ⟨δ, hδ, huc⟩ := Metric.continuousAt_iff.mp
      (hu_cd N).continuous.continuousAt (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun y hy hxy => ?_⟩
    have h1 := hN N le_rfl x hx
    have h2 := hN N le_rfl y hy
    have h3 := huc hxy
    rw [Real.dist_eq] at h1 h2 h3 ⊢
    have hsplit : u y - u x = ((u y - u_seq N y) + (u_seq N y - u_seq N x)) + (u_seq N x - u x) := by ring
    rw [hsplit]
    have ht1 := abs_add_le ((u y - u_seq N y) + (u_seq N y - u_seq N x)) (u_seq N x - u x)
    have ht2 := abs_add_le (u y - u_seq N y) (u_seq N y - u_seq N x)
    rw [abs_sub_comm (u_seq N x)] at ht1
    linarith
  have hu_bdry_eq : ∀ x : ℝ^9, ‖x‖ = R → u x = g x := by
    intro x hx
    have hx_cl : x ∈ Metric.closedBall (0 : ℝ^9) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have h1 : Tendsto (fun n => u_seq n x) atTop (𝓝 (u x)) := hu_lim_cl x hx_cl
    have h2 : Tendsto (fun n => u_seq n x) atTop (𝓝 (g x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hQ_unif ε hε
      exact ⟨N, fun n hn => by rw [Real.dist_eq, hu_bdry n x hx]; exact hN n hn x hx_cl⟩
    exact tendsto_nhds_unique h1 h2
  -- Global uniform bound B₀ on u_seq n on closedBall 0 R
  have hcomp_R : IsCompact (Metric.closedBall (0 : ℝ^9) R) := isCompact_closedBall 0 R
  have hne_R : (Metric.closedBall (0 : ℝ^9) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨xg, _, hxg⟩ := hcomp_R.exists_isMaxOn hne_R hg.continuous.abs.continuousOn
  obtain ⟨xf, _, hxf⟩ := hcomp_R.exists_isMaxOn hne_R hf_cont.abs
  let Mg : ℝ := |g xg|
  let Mf : ℝ := |f xf|
  let B₀ : ℝ := max (Mg + 1) ((Mf + 1) / 2)
  have hB₀_nn : 0 ≤ B₀ := le_trans (by dsimp [Mg]; linarith [abs_nonneg (g xg)]) (le_max_left _ _)
  have hu_global_bd : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ ≤ R → |u_seq n x| ≤ B₀ := by
    intro n
    refine ball_sup_bound hR (z := u_seq n)
      ((hu_cd n).of_le two_le_infty).contDiffOn (hu_cd n).continuous.continuousOn
      (fun x hx => ?_) (fun x hx => ?_)
    · have hx_cl : x ∈ Metric.closedBall (0 : ℝ^9) R := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hθx_cl : θ n • x ∈ Metric.closedBall (0 : ℝ^9) R := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hθ_pos n)]
        nlinarith [hθ_lt_one n, norm_nonneg x]
      rw [hu_pde n x]
      have h1 : |evalE (P n) x - fs n x| < 1 :=
        (hP_spec n x hx_cl).1.trans_le (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
      have h2 : |fs n x| ≤ Mf := hxf hθx_cl
      have htri := abs_add_le (evalE (P n) x - fs n x) (fs n x)
      rw [sub_add_cancel] at htri
      have hB : (Mf + 1) / 2 ≤ B₀ := le_max_right _ _
      linarith
    · have hx_cl : x ∈ Metric.closedBall (0 : ℝ^9) R := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      rw [hu_bdry n x hx]
      have h1 : |evalE (Q n) x - g x| < 1 :=
        (hQ_spec n x hx_cl).trans_le (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
      have h2 : |g x| ≤ Mg := hxg hx_cl
      have htri := abs_add_le (evalE (Q n) x - g x) (g x)
      rw [sub_add_cancel] at htri
      have hB : Mg + 1 ≤ B₀ := le_max_left _ _
      linarith
  -- Interior C^2 regularity and PDE at every point x ∈ ball 0 R
  have hloc : ∀ x : ℝ^9, ‖x‖ < R →
      ContDiffAt ℝ 2 u x ∧ -(Δ u) x + 2 * u x = f x := by
    intro x hx
    let ρ : ℝ := (‖x‖ + R) / 2
    have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg x]
    have hρ_lt : ρ < R := by dsimp [ρ]; linarith
    let ρ' : ℝ := ρ + 6 * ((R - ρ) / 7)
    have hρ'_pos : 0 < ρ' := by dsimp [ρ']; linarith
    have hρ'_lt : ρ' < R := by dsimp [ρ']; linarith
    have hsub_ball : Metric.closedBall (0 : ℝ^9) ρ' ⊆ Metric.ball (0 : ℝ^9) R := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hcomp' : IsCompact (Metric.closedBall (0 : ℝ^9) ρ') := isCompact_closedBall 0 ρ'
    have hne' : (Metric.closedBall (0 : ℝ^9) ρ').Nonempty := ⟨0, Metric.mem_closedBall_self hρ'_pos.le⟩
    -- Uniform C^2 bounds on f on closedBall 0 ρ'
    have hf1_cont : ∀ i : Fin 9, ContinuousOn (pderivE i f) (Metric.closedBall 0 ρ') := fun i => by
      intro z hz
      exact (contDiffAt_pderivE (n := 1)
        (hf_reg.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub_ball hz))) i).continuousAt.continuousWithinAt
    have hf2_cont : ∀ i j : Fin 9,
        ContinuousOn (pderivE j (pderivE i f)) (Metric.closedBall 0 ρ') := fun i j => by
      intro z hz
      have hcd : ContDiffAt ℝ 2 f z := hf_reg.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub_ball hz))
      have h1 : ContDiffAt ℝ 1 (pderivE i f) z := contDiffAt_pderivE (n := 1) hcd i
      exact (contDiffAt_pderivE (n := 0) h1 j).continuousAt.continuousWithinAt
    have hM1_ex : ∀ i : Fin 9, ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall (0 : ℝ^9) ρ',
        |pderivE i f z| ≤ M := fun i => by
      obtain ⟨z₀, _, hz₀⟩ := hcomp'.exists_isMaxOn hne' (hf1_cont i).abs
      exact ⟨|pderivE i f z₀|, abs_nonneg _, fun z hz => hz₀ hz⟩
    have hM2_ex : ∀ p : Fin 9 × Fin 9, ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall (0 : ℝ^9) ρ',
        |pderivE p.2 (pderivE p.1 f) z| ≤ M := fun p => by
      obtain ⟨z₀, _, hz₀⟩ := hcomp'.exists_isMaxOn hne' (hf2_cont p.1 p.2).abs
      exact ⟨|pderivE p.2 (pderivE p.1 f) z₀|, abs_nonneg _, fun z hz => hz₀ hz⟩
    let M1 : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 9 => Classical.choose (hM1_ex i))
    let M2 : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin 9 × Fin 9 => Classical.choose (hM2_ex p))
    have hM1_nn : 0 ≤ M1 :=
      le_trans (Classical.choose_spec (hM1_ex 0)).1
        (Finset.le_sup' (fun i : Fin 9 => Classical.choose (hM1_ex i)) (Finset.mem_univ (0 : Fin 9)))
    have hM2_nn : 0 ≤ M2 :=
      le_trans (Classical.choose_spec (hM2_ex (0, 0))).1
        (Finset.le_sup' (fun p : Fin 9 × Fin 9 => Classical.choose (hM2_ex p))
          (Finset.mem_univ ((0 : Fin 9), (0 : Fin 9))))
    have hM1_bd : ∀ i : Fin 9, ∀ z ∈ Metric.closedBall (0 : ℝ^9) ρ', |pderivE i f z| ≤ M1 :=
      fun i z hz => ((Classical.choose_spec (hM1_ex i)).2 z hz).trans
        (Finset.le_sup' (fun i : Fin 9 => Classical.choose (hM1_ex i)) (Finset.mem_univ i))
    have hM2_bd : ∀ i j : Fin 9, ∀ z ∈ Metric.closedBall (0 : ℝ^9) ρ',
        |pderivE j (pderivE i f) z| ≤ M2 := fun i j z hz =>
      ((Classical.choose_spec (hM2_ex (i, j))).2 z hz).trans
        (Finset.le_sup' (fun p : Fin 9 × Fin 9 => Classical.choose (hM2_ex p))
          (Finset.mem_univ (i, j)))
    have hP0_bd : ∀ n : ℕ, ∀ z : ℝ^9, ‖z‖ < ρ' → |evalE (P n) z| ≤ Mf + 1 := by
      intro n z hz
      have hz_cl : z ∈ Metric.closedBall (0 : ℝ^9) R := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hθz_cl : θ n • z ∈ Metric.closedBall (0 : ℝ^9) R := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hθ_pos n)]
        nlinarith [hθ_lt_one n, norm_nonneg z]
      have h1 : |evalE (P n) z - fs n z| < 1 :=
        (hP_spec n z hz_cl).1.trans_le
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
      have h2 : |fs n z| ≤ Mf := hxf hθz_cl
      have htri := abs_add_le (evalE (P n) z - fs n z) (fs n z)
      rw [sub_add_cancel] at htri; linarith
    have hP1_bd : ∀ n : ℕ, ∀ i : Fin 9, ∀ z : ℝ^9, ‖z‖ < ρ' →
        |pderivE i (evalE (P n)) z| ≤ M1 + 1 := by
      intro n i z hz
      have hz_cl : z ∈ Metric.closedBall (0 : ℝ^9) R := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hθz_cl : θ n • z ∈ Metric.closedBall (0 : ℝ^9) ρ' := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hθ_pos n)]
        nlinarith [hθ_lt_one n, norm_nonneg z]
      have hf_diff : DifferentiableAt ℝ f (θ n • z) :=
        (hf_reg.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub_ball hθz_cl))).differentiableAt (by norm_num)
      have h1 : |pderivE i (evalE (P n)) z - pderivE i (fs n) z| < 1 :=
        ((hP_spec n z hz_cl).2.1 i).trans_le
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
      have h2 : |pderivE i (fs n) z| ≤ M1 := by
        dsimp [fs]
        rw [pderivE_comp_smul (θ n) hf_diff i, abs_mul, abs_of_pos (hθ_pos n)]
        have hbd := hM1_bd i (θ n • z) hθz_cl
        nlinarith [hθ_lt_one n, abs_nonneg (pderivE i f (θ n • z))]
      have htri := abs_add_le (pderivE i (evalE (P n)) z - pderivE i (fs n) z) (pderivE i (fs n) z)
      rw [sub_add_cancel] at htri; linarith
    have hP2_bd : ∀ n : ℕ, ∀ i j : Fin 9, ∀ z : ℝ^9, ‖z‖ < ρ' →
        |pderivE j (pderivE i (evalE (P n))) z| ≤ M2 + 1 := by
      intro n i j z hz
      have hz_cl : z ∈ Metric.closedBall (0 : ℝ^9) R := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hθz_cl : θ n • z ∈ Metric.closedBall (0 : ℝ^9) ρ' := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hθ_pos n)]
        nlinarith [hθ_lt_one n, norm_nonneg z]
      have hf_cd : ContDiffAt ℝ 2 f (θ n • z) :=
        hf_reg.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub_ball hθz_cl))
      have h1 : |pderivE j (pderivE i (evalE (P n))) z - pderivE j (pderivE i (fs n)) z| < 1 :=
        ((hP_spec n z hz_cl).2.2 i j).trans_le
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
      have h2 : |pderivE j (pderivE i (fs n)) z| ≤ M2 := by
        dsimp [fs]
        rw [pderivE2_comp_smul (θ n) hf_cd i j, abs_mul, abs_of_pos (sq_pos_of_pos (hθ_pos n))]
        have hbd := hM2_bd i j (θ n • z) hθz_cl
        have hsq : (θ n) ^ 2 ≤ 1 := by nlinarith [hθ_pos n, hθ_lt_one n]
        nlinarith [abs_nonneg (pderivE j (pderivE i f) (θ n • z))]
      have htri := abs_add_le (pderivE j (pderivE i (evalE (P n))) z - pderivE j (pderivE i (fs n)) z)
        (pderivE j (pderivE i (fs n)) z)
      rw [sub_add_cancel] at htri; linarith
    have hP_lim : ∀ z : ℝ^9, ‖z‖ < R → Tendsto (fun n => evalE (P n) z) atTop (𝓝 (f z)) := by
      intro z hz
      have hz_cl : z ∈ Metric.closedBall (0 : ℝ^9) R := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hP_unif ε hε
      exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact hN n hn z hz_cl⟩
    have hx_ball : x ∈ Metric.ball (0 : ℝ^9) ρ := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [ρ]; linarith
    obtain ⟨hu_cd_loc, hu_pde_loc⟩ := h1_local_reg_and_pde hρ_pos hρ_lt
      hB₀_nn (by dsimp [Mf]; linarith [abs_nonneg (f xf)]) (by linarith) (by linarith)
      hu_cd hu_pde (fun n z hz => hu_global_bd n z hz.le) hP0_bd hP1_bd hP2_bd
      (fun z hz => hu_lim_cl z (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)) hP_lim
    exact ⟨hu_cd_loc.contDiffAt (Metric.isOpen_ball.mem_nhds hx_ball), hu_pde_loc x hx_ball⟩
  refine ⟨u, ?_, hu_cont, fun x hx => (hloc x hx).2, hu_bdry_eq⟩
  intro x hx
  have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
  exact (hloc x hxR).1.contDiffWithinAt

end SmoothBootstrapAndMain

end DeGiorgiH1

theorem OMA.solution : OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H2_R1.H1 :=
  DeGiorgiH1.h1_proof
