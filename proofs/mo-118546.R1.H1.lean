import OMAReductions.R_mo_118546_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace TemperedMultiplier118546

open OMA.S_mo_118546 FourierTransform TemperedDistribution
open scoped SchwartzMap

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev EuclTD (n : ℕ) := TemperedDistribution (Eucl n) ℂ

noncomputable def euc (n : ℕ) : E n ≃L[ℝ] Eucl n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

noncomputable def eucMap (n : ℕ) : TD n →L[ℂ] EuclTD n :=
  PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (euc n))

noncomputable def fromEuc (n : ℕ) : EuclTD n →L[ℂ] TD n :=
  PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (euc n).symm)

theorem transport_left (n : ℕ) (u : TD n) : fromEuc n (eucMap n u) = u := by
  ext1 f
  change u (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (euc n)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (euc n).symm f)) = u f
  congr 1

theorem transport_right (n : ℕ) (u : EuclTD n) : eucMap n (fromEuc n u) = u := by
  ext1 f
  change u (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (euc n).symm
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (euc n) f)) = u f
  congr 1

theorem transport_deriv {n : ℕ} (a : E n) (u : TD n) :
    eucMap n (LineDeriv.lineDerivOp a u) = LineDeriv.lineDerivOp (euc n a) (eucMap n u) := by
  ext1 f
  change LineDeriv.lineDerivOp a u (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (euc n) f) =
    LineDeriv.lineDerivOp (euc n a) (eucMap n u) f
  simp only [TemperedDistribution.lineDerivOp_apply_apply,
    SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
  rfl

noncomputable def transform (n : ℕ) : TD n →L[ℂ] EuclTD n :=
  (fourierCLM ℂ (EuclTD n)).comp (eucMap n)

theorem transform_injective (n : ℕ) : Function.Injective (transform n) := by
  intro u v huv
  change 𝓕 (eucMap n u) = 𝓕 (eucMap n v) at huv
  have h := congrArg (fun z : EuclTD n => fromEuc n (𝓕⁻ z)) huv
  simpa only [fourierInv_fourier_eq, transport_left] using h

theorem transform_surjective (n : ℕ) : Function.Surjective (transform n) := by
  intro u
  refine ⟨fromEuc n (𝓕⁻ u), ?_⟩
  change 𝓕 (eucMap n (fromEuc n (𝓕⁻ u))) = u
  rw [transport_right, fourier_fourierInv_eq]

noncomputable def freq {n : ℕ} (i : Fin n) (ξ : Eucl n) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) * (ξ i : ℂ)

theorem freq_growth {n : ℕ} (i : Fin n) : (freq i).HasTemperateGrowth := by
  unfold freq
  change (fun ξ : Eucl n => (2 * (Real.pi : ℂ) * Complex.I) *
    Complex.ofReal (EuclideanSpace.proj i ξ)).HasTemperateGrowth
  fun_prop

theorem inner_axis {n : ℕ} (i : Fin n) (ξ : Eucl n) :
    inner ℝ ξ (euc n (fun j => if i = j then 1 else 0)) = ξ i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ j, (if i = j then (1 : ℝ) else 0) * star (ξ j)) = ξ i
  simp only [star_trivial, ite_mul, one_mul, zero_mul]
  simp

theorem transform_partial {n : ℕ} (i : Fin n) (u : TD n) :
    transform n (partialOp i u) = smulLeftCLM ℂ (freq i) (transform n u) := by
  let axis : E n := fun j => if i = j then 1 else 0
  change 𝓕 (eucMap n (LineDeriv.lineDerivOp axis u)) = smulLeftCLM ℂ (freq i) (transform n u)
  rw [transport_deriv, fourier_lineDerivOp_eq]
  have h : (fun ξ : Eucl n => (inner ℝ ξ (euc n axis) : ℂ)) = fun ξ => (ξ i : ℂ) := by
    funext ξ
    rw [inner_axis]
  rw [h, ← ContinuousLinearMap.smul_apply, ← smulLeftCLM_smul]
  · rfl
  · change (fun ξ : Eucl n => Complex.ofReal (EuclideanSpace.proj i ξ)).HasTemperateGrowth
    fun_prop

theorem transform_iter {n : ℕ} (i : Fin n) (m : ℕ) (u : TD n) :
    transform n ((partialOp i)^[m] u) =
      smulLeftCLM ℂ (fun ξ => freq i ξ ^ m) (transform n u) := by
  induction m with
  | zero => simp [smulLeftCLM_const]
  | succ m ih =>
    rw [Function.iterate_succ_apply', transform_partial, ih]
    rw [smulLeftCLM_smulLeftCLM_apply (g₁ := fun ξ => freq i ξ ^ m)
      ((freq_growth i).pow m) (freq_growth i)]
    simp only [Pi.mul_apply, pow_succ]
    rfl

theorem list_growth {n : ℕ} (a : Fin n → ℕ) (L : List (Fin n)) :
    (fun ξ => (L.map fun i => freq i ξ ^ a i).prod).HasTemperateGrowth := by
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil]; fun_prop
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ((freq_growth i).pow (a i)).mul ih

theorem transform_fold {n : ℕ} (a : Fin n → ℕ) (L : List (Fin n)) (u : TD n) :
    transform n (L.foldl (fun u i => (partialOp i)^[a i] u) u) =
      smulLeftCLM ℂ (fun ξ => (L.map fun i => freq i ξ ^ a i).prod) (transform n u) := by
  induction L generalizing u with
  | nil => simp [smulLeftCLM_const]
  | cons i L ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih, transform_iter, smulLeftCLM_smulLeftCLM_apply (g₁ := fun ξ => freq i ξ ^ a i)
      ((freq_growth i).pow (a i)) (list_growth a L)]
    rfl

noncomputable def symbol {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (ξ : Eucl n) : ℂ :=
  ∑ a ∈ P.support, P.coeff a * ∏ i : Fin n, freq i ξ ^ a i

theorem symbol_growth {n : ℕ} (P : MvPolynomial (Fin n) ℂ) : (symbol P).HasTemperateGrowth := by
  unfold symbol
  apply Function.HasTemperateGrowth.sum
  intro a ha
  simp only [Fin.prod_univ_def]
  exact (Function.HasTemperateGrowth.const (P.coeff a)).mul (list_growth a (List.finRange n))

theorem transform_symbol {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (u : TD n) :
    transform n (applySymbol P u) = smulLeftCLM ℂ (symbol P) (transform n u) := by
  classical
  unfold applySymbol symbol
  rw [map_sum, smulLeftCLM_sum]
  · simp only [ContinuousLinearMap.sum_apply, map_smul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [transform_fold]
    simp only [Fin.prod_univ_def]
    rw [← ContinuousLinearMap.smul_apply, ← smulLeftCLM_smul (list_growth a (List.finRange n))]
    rfl
  · intro a ha
    simp only [Fin.prod_univ_def]
    exact (Function.HasTemperateGrowth.const (P.coeff a)).mul (list_growth a (List.finRange n))

end TemperedMultiplier118546

open OMA.S_mo_118546 TemperedDistribution TemperedMultiplier118546

theorem OMA.solution : OMA.R_mo_118546_R1.H1 := by
  intro n P
  change (∃ g : Eucl n → ℂ, g.HasTemperateGrowth ∧ ∀ ξ, symbol P ξ * g ξ = 1) →
    Function.Surjective (applySymbol P)
  intro ⟨g, hg, hinv⟩ u
  obtain ⟨v, hv⟩ := transform_surjective n (smulLeftCLM ℂ g (transform n u))
  refine ⟨v, transform_injective n ?_⟩
  rw [transform_symbol, hv, smulLeftCLM_smulLeftCLM_apply hg (symbol_growth P)]
  have he : g * symbol P = fun _ => 1 := by
    funext ξ
    rw [Pi.mul_apply, mul_comm]
    exact hinv ξ
  rw [he, smulLeftCLM_const, one_smul]
