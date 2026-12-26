import OMAStatements.S_arxiv_2603_17939
import Mathlib

section
open scoped Topology ContDiff Matrix ComplexOrder
open OMA.S_arxiv_2603_17939

private noncomputable def conjCLE (n : ℕ) : (Fin n → ℂ) ≃L[ℝ] (Fin n → ℂ) :=
  .piCongrRight fun _ => Complex.conjCLE

private lemma conjVec_conjVec {n : ℕ} (z : Fin n → ℂ) : conjVec (conjVec z) = z := by
  ext j; simp [conjVec]

private lemma conjVec_I_smul {n : ℕ} (v : Fin n → ℂ) :
    conjVec (Complex.I • v) = -(Complex.I • conjVec v) := by
  ext j; simp [conjVec]

private noncomputable def leviForm {n : ℕ} (f : (Fin n → ℂ) → ℝ) (y v : Fin n → ℂ) : ℝ :=
  sndDeriv f y v v + sndDeriv f y (Complex.I • v) (Complex.I • v)

private lemma complexHessian_isHermitian {n : ℕ} {f : (Fin n → ℂ) → ℝ} {y : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f y) : (complexHessian f y).IsHermitian := by
  have hsymm : IsSymmSndFDerivAt ℝ f y := hf.isSymmSndFDerivAt (by simp)
  ext j k
  refine Complex.ext ?_ ?_ <;>
  simp only [Matrix.conjTranspose_apply, Complex.star_def, complexHessian, sndDeriv,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, hsymm.eq (Pi.single k 1) (Pi.single j 1),
    hsymm.eq (Pi.single k Complex.I) (Pi.single j Complex.I),
    hsymm.eq (Pi.single k 1) (Pi.single j Complex.I),
    hsymm.eq (Pi.single k Complex.I) (Pi.single j 1)] <;>
  ring

private lemma vec_expand_real {n : ℕ} (v : Fin n → ℂ) :
    v = ∑ j : Fin n, ((v j).re • (Pi.single j 1 : Fin n → ℂ) +
      (v j).im • (Pi.single j Complex.I : Fin n → ℂ)) := by
  ext k
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  rw [Finset.sum_eq_single k]
  · simp [Complex.re_add_im]
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb.symm]
  · simp

private lemma bilin_quad_expand {n : ℕ}
    (B : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ) (v : Fin n → ℂ) :
    B v v + B (Complex.I • v) (Complex.I • v) =
      ∑ j : Fin n, ∑ k : Fin n,
        (((v j).re * (v k).re + (v j).im * (v k).im) *
            (B (Pi.single j 1) (Pi.single k 1) +
              B (Pi.single j Complex.I) (Pi.single k Complex.I)) +
          ((v j).re * (v k).im - (v j).im * (v k).re) *
            (B (Pi.single j 1) (Pi.single k Complex.I) -
              B (Pi.single j Complex.I) (Pi.single k 1))) := by
  have expand_pair : ∀ u : Fin n → ℂ,
      B u u = ∑ j : Fin n, ∑ k : Fin n,
        ((u j).re * (u k).re * B (Pi.single j 1) (Pi.single k 1) +
         (u j).re * (u k).im * B (Pi.single j 1) (Pi.single k Complex.I) +
         (u j).im * (u k).re * B (Pi.single j Complex.I) (Pi.single k 1) +
         (u j).im * (u k).im * B (Pi.single j Complex.I) (Pi.single k Complex.I)) := by
    intro u
    conv_lhs => rw [vec_expand_real u]
    let w : Fin n → (Fin n → ℂ) := fun j => (u j).re • (Pi.single j 1 : Fin n → ℂ) +
      (u j).im • (Pi.single j Complex.I : Fin n → ℂ)
    change B (∑ j : Fin n, w j) (∑ k : Fin n, w k) = _
    have houter : B (∑ j : Fin n, w j) = ∑ j : Fin n, B (w j) := map_sum B w Finset.univ
    rw [houter, sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [w, map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [expand_pair v, expand_pair (Complex.I • v), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im]
  ring

private lemma quad {n : ℕ} {f : (Fin n → ℂ) → ℝ} {y : Fin n → ℂ} (hf : ContDiffAt ℝ 2 f y)
    (v : Fin n → ℂ) : star v ⬝ᵥ (complexHessian f y *ᵥ v) = (leviForm f y v / 4 : ℝ) := by
  refine Complex.ext ?_ ((complexHessian_isHermitian hf).im_star_dotProduct_mulVec_self v)
  have h1 : star v ⬝ᵥ (complexHessian f y *ᵥ v) =
      ∑ j : Fin n, ∑ k : Fin n, starRingEnd ℂ (v j) * complexHessian f y j k * v k := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [h1, Complex.re_sum, Complex.ofReal_re, leviForm, sndDeriv, sndDeriv, bilin_quad_expand]
  simp_rw [Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [complexHessian, sndDeriv, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma fderiv_antiholo {n : ℕ} {g : (Fin n → ℂ) → (Fin n → ℂ)} {x : Fin n → ℂ}
    (hg : ContDiffAt ℂ 2 (fun w => g (conjVec w)) (conjVec x)) :
    ContDiffAt ℝ 2 g x ∧
      ∀ v : Fin n → ℂ, fderiv ℝ g x (Complex.I • v) = -(Complex.I • fderiv ℝ g x v) := by
  let h : (Fin n → ℂ) → (Fin n → ℂ) := fun w => g (conjVec w)
  have hcomp : g = h ∘ conjCLE n := funext fun w => congr_arg g (conjVec_conjVec w).symm
  have hcd : ContDiffAt ℝ 2 g x := by
    rw [hcomp]
    exact (hg.restrict_scalars ℝ).comp x (conjCLE n).contDiff.contDiffAt
  have hdg : HasFDerivAt g
      (((fderiv ℂ h (conjVec x)).restrictScalars ℝ).comp (conjCLE n).toContinuousLinearMap) x := by
    rw [hcomp]
    exact ((hg.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).comp x
      (conjCLE n).hasFDerivAt
  refine ⟨hcd, fun v => ?_⟩
  rw [hdg.fderiv]
  change (fderiv ℂ h (conjVec x)) (conjVec (Complex.I • v)) =
    -(Complex.I • (fderiv ℂ h (conjVec x)) (conjVec v))
  rw [conjVec_I_smul, map_neg, map_smul]

private lemma fderiv_apply_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {z w : E}
    (hg : ContDiffAt ℝ 2 g z) :
    HasFDerivAt (fun x => fderiv ℝ g x w)
      ((ContinuousLinearMap.apply ℝ F w).comp (fderiv ℝ (fderiv ℝ g) z)) z :=
  (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp z
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

private lemma antiholo_harmonic {n : ℕ} {g : (Fin n → ℂ) → (Fin n → ℂ)} {z : Fin n → ℂ}
    (hg : ContDiffAt ℝ 2 g z)
    (hanti : ∀ᶠ x in 𝓝 z, ∀ v : Fin n → ℂ,
      fderiv ℝ g x (Complex.I • v) = -(Complex.I • fderiv ℝ g x v))
    (v : Fin n → ℂ) :
    fderiv ℝ (fderiv ℝ g) z v v +
      fderiv ℝ (fderiv ℝ g) z (Complex.I • v) (Complex.I • v) = 0 := by
  have hrel : ∀ u, fderiv ℝ (fderiv ℝ g) z u (Complex.I • v) =
      -(Complex.I • fderiv ℝ (fderiv ℝ g) z u v) := fun u => by
    simpa using DFunLike.congr_fun ((fderiv_apply_deriv hg).unique
      (((fderiv_apply_deriv hg).fun_const_smul Complex.I).fun_neg.congr_of_eventuallyEq
        (hanti.mono fun x hx => hx v))) u
  rw [hrel, (hg.isSymmSndFDerivAt (by simp)).eq (Complex.I • v) v, hrel]
  simp [smul_smul]

private lemma leviForm_comp_antiholo {n : ℕ}
    {f : (Fin n → ℂ) → ℝ} {g : (Fin n → ℂ) → (Fin n → ℂ)} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f (g z))
    (hg : ContDiffAt ℝ 2 g z)
    (hanti : ∀ᶠ x in 𝓝 z, ∀ v : Fin n → ℂ,
      fderiv ℝ g x (Complex.I • v) = -(Complex.I • fderiv ℝ g x v))
    (v : Fin n → ℂ) :
    leviForm (f ∘ g) z v = leviForm f (g z) (fderiv ℝ g z v) := by
  have hchain : ∀ w : Fin n → ℂ,
      sndDeriv (f ∘ g) z w w =
        sndDeriv f (g z) (fderiv ℝ g z w) (fderiv ℝ g z w) +
          fderiv ℝ f (g z) (fderiv ℝ (fderiv ℝ g) z w w) := fun w => by
    have hcomp_ev : (fun x => fderiv ℝ (f ∘ g) x w) =ᶠ[𝓝 z]
        (fun x => fderiv ℝ f (g x) (fderiv ℝ g x w)) := by
      filter_upwards [hg.continuousAt.eventually (hf.eventually (by simp)),
        hg.eventually (by simp)] with x hfx hgx
      rw [fderiv_comp x (hfx.differentiableAt two_ne_zero) (hgx.differentiableAt two_ne_zero),
        ContinuousLinearMap.comp_apply]
    simpa [sndDeriv, add_comm] using DFunLike.congr_fun
      (((fderiv_apply_deriv (hf.comp z hg)).congr_of_eventuallyEq hcomp_ev.symm).unique
        ((((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp
          z (hg.differentiableAt two_ne_zero).hasFDerivAt).clm_apply
            (fderiv_apply_deriv (w := w) hg))) w
  have := DFunLike.congr_arg (fderiv ℝ f (g z)) (antiholo_harmonic hg hanti v)
  rw [map_add, map_zero] at this
  rw [leviForm, leviForm, hchain, hchain, hanti.self_of_nhds v]
  simp only [sndDeriv, map_neg, ContinuousLinearMap.neg_apply, neg_neg]
  linarith

private lemma sndDeriv_congr {n : ℕ} {f₁ f₂ : (Fin n → ℂ) → ℝ} {y : Fin n → ℂ}
    (h : f₁ =ᶠ[𝓝 y] f₂) : complexHessian f₁ y = complexHessian f₂ y := by
  ext j k
  simp [complexHessian, sndDeriv, (h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_17939.main := by
  intro n X _ _ _ Y _ _ _ σ ⟨hσ, _, hσ_holo, hσ_inv_holo⟩ ψ
  constructor
  all_goals
    intro hψ eX heX z hz
    let eY := chartAt (Fin n → ℂ) (σ (eX.symm z))
    have heY : eY ∈ atlas (Fin n → ℂ) Y := chart_mem_atlas _ _
    let g := fun w => eY (σ (eX.symm w))
    have hzU : σ (eX.symm z) ∈ eY.source := mem_chart_source _ _
    have hU := (eX.isOpen_inter_preimage_symm (eY.open_source.preimage hσ)).mem_nhds ⟨hz, hzU⟩
    have hgz : g z ∈ eY.target := eY.map_source hzU
    have hanti := Filter.eventually_of_mem hU fun w hw =>
      fderiv_antiholo (g := g) (hσ_holo eX heX eY heY w hw.1 hw.2)
    have hg := hanti.self_of_nhds.1
    have hA := hanti.mono fun _ h => h.2
    have hh := (fderiv_antiholo (g := fun w => eX (σ.symm (eY.symm w)))
      (hσ_inv_holo eY heY eX heX (g z) hgz (by simp [g, eY.left_inv hzU, eX.map_target hz]))).1
    have hL := ((hh.differentiableAt two_ne_zero).hasFDerivAt.comp z
      (hg.differentiableAt two_ne_zero).hasFDerivAt).unique ((hasFDerivAt_id z).congr_of_eventuallyEq
        (by filter_upwards [hU] with w hw; simp [g, eY.left_inv hw.2, eX.right_inv hw.1]))
    obtain ⟨hf, hpos⟩ := hψ eY heY _ hgz
    have hc := hf.comp z hg
    have hfeq : (ψ ∘ σ) ∘ eX.symm =ᶠ[𝓝 z] (ψ ∘ eY.symm) ∘ g := by
      filter_upwards [hU] with w hw; simp [g, eY.left_inv hw.2]
    refine ⟨hc.congr_of_eventuallyEq hfeq, ?_⟩
    rw [sndDeriv_congr hfeq]
  · exact .of_dotProduct_mulVec_nonneg (complexHessian_isHermitian hc) fun v => by
      rw [quad hc, leviForm_comp_antiholo hf hg hA, ← quad hf]
      exact hpos.dotProduct_mulVec_nonneg _
  · exact .of_dotProduct_mulVec_pos (complexHessian_isHermitian hc) fun v hv => by
      rw [quad hc, leviForm_comp_antiholo hf hg hA, ← quad hf]
      exact hpos.dotProduct_mulVec_pos fun h0 =>
        hv (by simpa [h0] using (DFunLike.congr_fun hL v).symm)

end
