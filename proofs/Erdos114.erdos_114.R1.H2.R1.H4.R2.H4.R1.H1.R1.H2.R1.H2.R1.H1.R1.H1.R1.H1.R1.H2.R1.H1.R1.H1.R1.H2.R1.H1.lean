import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

open Polynomial MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace OMA.O325E114

/-- Lebesgue integrals scale under a dilation of a finite-dimensional real space. -/
lemma lint_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ≥0∞) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ x, f (r • x) ∂μ = ENNReal.ofReal |r ^ Module.finrank ℝ E|⁻¹ * ∫⁻ x, f x ∂μ := by
  have hm := Measure.map_addHaar_smul μ hr
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero r hr).toMeasurableEquiv
  have heq := (lintegral_map_equiv f e (μ := μ)).symm
  have he : (⇑e : E → E) = fun x => r • x := rfl
  rw [he, hm, lintegral_smul_measure, smul_eq_mul, abs_inv] at heq
  exact heq

lemma eval_ofFn {n : ℕ} (f : Fin n → ℂ) (w : ℂ) :
    ((((List.ofFn f : Multiset ℂ)).map fun a => X - C a).prod).eval w = ∏ i, (w - f i) := by
  rw [eval_multiset_prod, Multiset.map_map, Multiset.map_coe, Multiset.prod_coe,
    List.map_ofFn, List.prod_ofFn]
  simp [Function.comp_def]

lemma E_scale {n : ℕ} (η : Fin n → ℂ) {R : ℝ} (hR : 0 < R) :
    ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖1/(z - (R:ℂ) * η j)‖) - ‖∑ j, (1/(z - (R:ℂ) * η j))‖)
      = ENNReal.ofReal R *
        ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖1/(z - η j)‖) - ‖∑ j, (1/(z - η j))‖) := by
  have hRc : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  set F : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal ((∑ j, ‖1/(z - η j)‖) - ‖∑ j, (1/(z - η j))‖)
    with hF
  have hpt : ∀ z : ℂ,
      ENNReal.ofReal ((∑ j, ‖1/(z - (R:ℂ) * η j)‖) - ‖∑ j, (1/(z - (R:ℂ) * η j))‖)
        = ENNReal.ofReal R⁻¹ * F (R⁻¹ • z) := by
    intro z
    have hu : ∀ j, 1/(z - (R:ℂ) * η j) = (R:ℂ)⁻¹ * (1/((R⁻¹ • z) - η j)) := by
      intro j
      have h1 : (R⁻¹ • z) - η j = (R:ℂ)⁻¹ * (z - (R:ℂ) * η j) := by
        rw [Complex.real_smul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hRc, one_mul]
        push_cast; ring
      rw [h1, one_div, one_div, mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ hRc, one_mul]
    simp only [hF, hu, norm_mul, ← Finset.mul_sum, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR]
    rw [← mul_sub, ENNReal.ofReal_mul (inv_nonneg.mpr hR.le)]
  simp only [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lint_smul (volume : Measure ℂ) F (inv_ne_zero hR.ne'), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le)]
  congr 2
  rw [Complex.finrank_real_complex, inv_pow, abs_inv, inv_inv, abs_of_pos (by positivity)]
  field_simp

lemma D_scale {m : ℕ} (G q : ℂ[X]) {R : ℝ} (hR : 0 < R)
    (hGq : ∀ w : ℂ, G.eval w = (R:ℂ) ^ m * q.eval ((R:ℂ)⁻¹ * w)) (c e : ℂ) (M : ℝ≥0∞) :
    ∫⁻ h : ℝ, M - (({x : ℝ | (c * G.eval (e * ((x:ℂ) + (h:ℂ) * Complex.I))).im = 0}.encard
        : ℝ≥0∞))
      = ENNReal.ofReal R * ∫⁻ h : ℝ, M -
        (({x : ℝ | (c * q.eval (e * ((x:ℂ) + (h:ℂ) * Complex.I))).im = 0}.encard : ℝ≥0∞)) := by
  have hRc : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have key : ∀ x h : ℝ, (c * G.eval (e * ((x:ℂ) + (h:ℂ) * Complex.I))).im
      = R ^ m * (c * q.eval (e * (((R⁻¹ * x : ℝ) : ℂ) + ((R⁻¹ * h : ℝ) : ℂ) * Complex.I))).im := by
    intro x h
    rw [hGq]
    have h2 : (R:ℂ)⁻¹ * (e * ((x:ℂ) + (h:ℂ) * Complex.I))
        = e * (((R⁻¹ * x : ℝ) : ℂ) + ((R⁻¹ * h : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h2, show c * ((R:ℂ) ^ m * q.eval (e * (((R⁻¹ * x : ℝ) : ℂ)
        + ((R⁻¹ * h : ℝ) : ℂ) * Complex.I)))
        = ((R ^ m : ℝ) : ℂ) * (c * q.eval (e * (((R⁻¹ * x : ℝ) : ℂ)
        + ((R⁻¹ * h : ℝ) : ℂ) * Complex.I))) by push_cast; ring]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  set Fq : ℝ → ℝ≥0∞ := fun h => M -
    (({x : ℝ | (c * q.eval (e * ((x:ℂ) + (h:ℂ) * Complex.I))).im = 0}.encard : ℝ≥0∞)) with hFq
  have hset : ∀ h : ℝ,
      {x : ℝ | (c * G.eval (e * ((x:ℂ) + (h:ℂ) * Complex.I))).im = 0}
        = (fun y : ℝ => R * y) ''
          {y : ℝ | (c * q.eval (e * ((y:ℂ) + ((R⁻¹ * h : ℝ):ℂ) * Complex.I))).im = 0} := by
    intro h
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hx
      rw [key] at hx
      refine ⟨R⁻¹ * x, (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hR.ne'), ?_⟩
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
    · rintro ⟨y, hy, rfl⟩
      rw [key, inv_mul_cancel_left₀ hR.ne', hy, mul_zero]
  have hpt : ∀ h : ℝ, M - (({x : ℝ | (c * G.eval (e * ((x:ℂ) + (h:ℂ) * Complex.I))).im = 0}.encard
        : ℝ≥0∞)) = Fq (R⁻¹ • h) := by
    intro h
    rw [hset, (mul_right_injective₀ hR.ne').encard_image, hFq, smul_eq_mul]
  simp only [hpt]
  rw [lint_smul (volume : Measure ℝ) Fq (inv_ne_zero hR.ne'), Module.finrank_self, pow_one,
    abs_inv, inv_inv, abs_of_pos hR]

end OMA.O325E114

open OMA.O325E114 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1
  intro E D m k a b ha hb hyp G hG hd hc ξ₀ hξ R hR hM ψ
  let ξ : Fin m → ℂ := fun i => ξ₀ (Fin.cast hd.symm i)
  have hofFn : (List.ofFn ξ : Multiset ℂ) = (List.ofFn ξ₀ : Multiset ℂ) := by
    have haux : ∀ (k : ℕ) (h : G.natDegree = k),
        List.ofFn (fun i : Fin k => ξ₀ (Fin.cast h.symm i)) = List.ofFn ξ₀ := by
      rintro _ rfl; rfl
    exact congrArg (fun l : List ℂ => (l : Multiset ℂ)) (haux m hd)
  have hξ' : (List.ofFn ξ : Multiset ℂ) = G.roots := by rw [hofFn, hξ]
  have hM' : ∀ i : Fin m, ‖ξ i‖ ≤ R := fun i => hM (Fin.cast hd.symm i)
  have hEeq : E G.natDegree ξ₀ = E m ξ := by
    have haux : ∀ (k : ℕ) (h : G.natDegree = k),
        E G.natDegree ξ₀ = E k (fun i : Fin k => ξ₀ (Fin.cast h.symm i)) := by
      rintro _ rfl; rfl
    exact haux m hd
  rw [hEeq]
  -- product form of G
  have hcard : Multiset.card G.roots = m := by
    rw [← hξ', Multiset.coe_card, List.length_ofFn]
  have hGprod : G = (((List.ofFn ξ : Multiset ℂ)).map fun a => X - C a).prod := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (by rwa [hd] : Multiset.card G.roots = G.natDegree)
    rw [hG.leadingCoeff, C_1, one_mul, ← hξ'] at this
    exact this.symm
  have hm0 : m ≠ 0 := by
    intro h0
    have h1 := hG.coeff_natDegree
    rw [hd, h0] at h1
    rw [h0] at hc
    simp only [Nat.zero_sub] at hc
    rw [hc] at h1
    exact zero_ne_one h1
  rcases hR.lt_or_eq with hRpos | hR0
  · -- rescale to the unit disc
    have hRc : (R:ℂ) ≠ 0 := by exact_mod_cast hRpos.ne'
    set η : Fin m → ℂ := fun i => ξ i / R with hη
    set q : ℂ[X] := (((List.ofFn η : Multiset ℂ)).map fun a => X - C a).prod with hq
    have hqm : q.Monic := monic_multiset_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
    have hqd : q.natDegree = m := by
      rw [hq, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.coe_card, List.length_ofFn]
    have hqr : (List.ofFn η : Multiset ℂ) = q.roots := by
      rw [hq, roots_multiset_prod_X_sub_C]
    have hsumξ : ∑ i, ξ i = 0 := by
      have h1 := multiset_prod_X_sub_C_nextCoeff ((List.ofFn ξ : Multiset ℂ))
      rw [← hGprod, nextCoeff_of_natDegree_pos (by omega), hd, hc,
        Multiset.sum_coe, List.sum_ofFn] at h1
      exact neg_eq_zero.mp h1.symm
    have hqc : q.coeff (m - 1) = 0 := by
      have h1 := multiset_prod_X_sub_C_nextCoeff ((List.ofFn η : Multiset ℂ))
      rw [← hq, nextCoeff_of_natDegree_pos (by omega), hqd, Multiset.sum_coe,
        List.sum_ofFn] at h1
      rw [h1, hη]
      simp only
      rw [← Finset.sum_div, hsumξ, zero_div, neg_zero]
    have hηb : ∀ i, ‖η i‖ ≤ 1 := by
      intro i
      rw [hη]
      simp only
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos,
        div_le_one hRpos]
      exact hM' i
    have H := hyp q hqm hqd hqc η hqr hηb ψ
    have hξη : ξ = fun j => (R:ℂ) * η j := by
      funext j; rw [hη]; field_simp
    have hGq : ∀ w : ℂ, G.eval w = (R:ℂ) ^ m * q.eval ((R:ℂ)⁻¹ * w) := by
      intro w
      rw [hGprod, hq, eval_ofFn, eval_ofFn, hξη]
      rw [show (R:ℂ) ^ m = ∏ _i : Fin m, (R:ℂ) by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hRc, one_mul]
    have hE : E m ξ = ENNReal.ofReal R * E m η := by
      simp only [E]
      rw [hξη, E_scale η hRpos, mul_left_comm]
    have hD : D m G k ψ = ENNReal.ofReal R * D m q k ψ := by
      simp only [D]
      rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      refine lintegral_congr fun θ => ?_
      exact D_scale G q hRpos hGq _ _ _
    rw [hE, hD, ENNReal.ofReal_mul hRpos.le, mul_left_comm, ← mul_add]
    gcongr
  · -- all roots vanish
    subst hR0
    have hz : ∀ i, ξ i = 0 := fun i => norm_le_zero_iff.mp (hM' i)
    have hE : E m ξ = 0 := by
      simp only [E, hz, sub_zero]
      have : ∀ z : ℂ, (∑ _j : Fin m, ‖1 / z‖) - ‖∑ _j : Fin m, 1 / z‖ = 0 := by
        intro z
        simp [Finset.sum_const]
      simp [ENNReal.ofReal_zero]
    rw [hE, mul_zero]
    exact zero_le
