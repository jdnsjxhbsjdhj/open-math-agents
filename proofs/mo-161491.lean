import OMAStatements.S_mo_161491
import Mathlib

open OMA.S_mo_161491

theorem OMA.solution : type_of% @OMA.S_mo_161491.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Differentiating U(t)^H H U(t) = H at t = 0 gives A^H H + H A = 0
    intro n U H hdiff h0 hpres
    dsimp only
    ext i j
    have hentry : ∀ t : ℝ,
        ∑ k : Fin n, ∑ l : Fin n, starRingEnd ℂ (U k i t) * H k l * U l j t = H i j := fun t => by
      have ht := congr_fun (congr_fun (hpres t) i) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Finset.sum_mul] at ht
      rw [Finset.sum_comm]
      simpa only [mul_assoc, Complex.star_def] using ht
    have hconj_deriv : ∀ a b : Fin n,
        HasDerivAt (fun t : ℝ => starRingEnd ℂ (U a b t)) (starRingEnd ℂ (deriv (U a b) 0)) 0 :=
      fun a b => Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (hdiff a b).hasDerivAt
    have hterm_deriv : ∀ k l : Fin n,
        HasDerivAt (fun t : ℝ => starRingEnd ℂ (U k i t) * H k l * U l j t)
          (starRingEnd ℂ (deriv (U k i) 0) * H k l * U l j 0 +
           starRingEnd ℂ (U k i 0) * H k l * deriv (U l j) 0) 0 := fun k l => by
      have h1 := ((hconj_deriv k i).mul_const (H k l)).mul (hdiff l j).hasDerivAt
      exact h1.congr_deriv (by ring)
    have hsum_deriv : HasDerivAt
        (fun t : ℝ => ∑ k : Fin n, ∑ l : Fin n, starRingEnd ℂ (U k i t) * H k l * U l j t)
        (∑ k : Fin n, ∑ l : Fin n,
          (starRingEnd ℂ (deriv (U k i) 0) * H k l * U l j 0 +
           starRingEnd ℂ (U k i 0) * H k l * deriv (U l j) 0)) 0 :=
      HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => hterm_deriv k l
    have hconst : deriv
        (fun t : ℝ => ∑ k : Fin n, ∑ l : Fin n, starRingEnd ℂ (U k i t) * H k l * U l j t) 0 = 0 := by
      rw [show (fun t : ℝ => ∑ k : Fin n, ∑ l : Fin n, starRingEnd ℂ (U k i t) * H k l * U l j t) =
          fun _ => H i j from funext hentry]
      exact deriv_const 0 (H i j)
    rw [hsum_deriv.deriv] at hconst
    simp only [h0, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hconst
    simp only [apply_ite (starRingEnd ℂ), map_one, map_zero, ite_mul, one_mul, zero_mul] at hconst
    have hpull : (∑ k : Fin n, ∑ l : Fin n, if k = i then H k l * deriv (U l j) 0 else 0) =
        ∑ l : Fin n, H i l * deriv (U l j) 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro habs; exact absurd (Finset.mem_univ i) habs
    rw [hpull] at hconst
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.zero_apply, Complex.star_def]
    exact hconst
  · -- (2) Unitary holonomy preserves l^2 norm, |det U| = 1, and eigenvalues lie on S^1
    intro n U hU
    have hnorm : ∀ v : Fin n → ℂ, (∑ i : Fin n, ‖U.mulVec v i‖ ^ 2) = ∑ i : Fin n, ‖v i‖ ^ 2 := by
      intro v
      have hdot : star (U.mulVec v) ⬝ᵥ U.mulVec v = star v ⬝ᵥ v := by
        calc star (U.mulVec v) ⬝ᵥ U.mulVec v
            = Matrix.vecMul (star v) U.conjTranspose ⬝ᵥ U.mulVec v := by rw [Matrix.star_mulVec]
          _ = Matrix.vecMul (Matrix.vecMul (star v) U.conjTranspose) U ⬝ᵥ v := by
              rw [Matrix.dotProduct_mulVec]
          _ = Matrix.vecMul (star v) (U.conjTranspose * U) ⬝ᵥ v := by rw [Matrix.vecMul_vecMul]
          _ = star v ⬝ᵥ v := by rw [hU, Matrix.vecMul_one]
      have hlhs : star (U.mulVec v) ⬝ᵥ U.mulVec v =
          ((∑ i : Fin n, ‖U.mulVec v i‖ ^ 2 : ℝ) : ℂ) := by
        rw [dotProduct, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hrhs : star v ⬝ᵥ v = ((∑ i : Fin n, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        rw [dotProduct, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hlhs, hrhs] at hdot
      exact_mod_cast hdot
    have hdet : ‖U.det‖ = 1 := by
      have hd := congr_arg Matrix.det hU
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hd
      have hsq : ‖U.det‖ ^ 2 = 1 := by
        have h1 : ((‖U.det‖ ^ 2 : ℝ) : ℂ) = 1 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
          exact hd
        exact_mod_cast h1
      nlinarith [norm_nonneg U.det]
    refine ⟨hnorm, hdet, fun lam v hv heig => ?_⟩
    have hn := hnorm v
    rw [heig] at hn
    have hlhs : (∑ i : Fin n, ‖(lam • v) i‖ ^ 2) = ‖lam‖ ^ 2 * ∑ i : Fin n, ‖v i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply, mul_pow]
    rw [hlhs] at hn
    have hv_pos : 0 < ∑ i : Fin n, ‖v i‖ ^ 2 := by
      have hex : ∃ i : Fin n, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
        (Finset.single_le_sum (fun i _ => sq_nonneg ‖v i‖) (Finset.mem_univ i₀))
    have hsq : ‖lam‖ ^ 2 = 1 := by nlinarith
    nlinarith [norm_nonneg lam]
  · -- (3) Indefinite signature H = diag(1, -1) preserved by unbounded boosts
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply]
      fin_cases i <;> fin_cases j <;> simp [indefH]
    · rw [Matrix.det_fin_two]; simp [indefH]
    · intro t
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      have hid : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
      have hidC : (Real.cosh t : ℂ) ^ 2 - (Real.sinh t : ℂ) ^ 2 = 1 := by exact_mod_cast hid
      fin_cases i <;> fin_cases j <;>
        (simp only [boostB, indefH, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal, mul_one, mul_neg,
          mul_zero, add_zero, zero_add];
         first | linear_combination hidC | linear_combination -hidC | ring)
    · have hge : ∀ t : ℝ, Real.exp t / 2 ≤ (boostB t 0 0).re := fun t => by
        simp only [boostB, Matrix.cons_val_zero, Complex.ofReal_re, Real.cosh_eq]
        linarith [Real.exp_pos (-t)]
      have hexp : Filter.Tendsto (fun t : ℝ => Real.exp t / 2) Filter.atTop Filter.atTop := by
        simpa [div_eq_mul_inv] using Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
          Real.tendsto_exp_atTop
      exact Filter.tendsto_atTop_mono hge hexp
