import OMAStatements.S_mo_169239
import Mathlib

open OMA.S_mo_169239

private lemma mink_v0_lt (p v : Fin 4 → ℝ) (hp : mink p p = -1) (hp0 : 0 < p 0)
    (hpv : mink p v = 0) (hv : mink v v = 1) : |v 0| < p 0 := by
  unfold mink at hp hpv hv
  have hlag : (p 1 * v 1 + p 2 * v 2 + p 3 * v 3) ^ 2 +
      (p 1 * v 2 - p 2 * v 1) ^ 2 + (p 1 * v 3 - p 3 * v 1) ^ 2 +
      (p 2 * v 3 - p 3 * v 2) ^ 2 =
      (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by ring
  have hcs : (p 0 * v 0) ^ 2 ≤ (p 0 ^ 2 - 1) * (v 0 ^ 2 + 1) := by
    have hdot : p 1 * v 1 + p 2 * v 2 + p 3 * v 3 = p 0 * v 0 := by linarith
    have hp_sp : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = p 0 ^ 2 - 1 := by linarith
    have hv_sp : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = v 0 ^ 2 + 1 := by linarith
    rw [hdot, hp_sp, hv_sp] at hlag
    nlinarith [sq_nonneg (p 1 * v 2 - p 2 * v 1), sq_nonneg (p 1 * v 3 - p 3 * v 1),
               sq_nonneg (p 2 * v 3 - p 3 * v 2)]
  have hsq : v 0 ^ 2 < p 0 ^ 2 := by nlinarith
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq hp0.le)

private lemma hypGeod_deriv (p v : Fin 4 → ℝ) (i : Fin 4) (s : ℝ) :
    deriv (fun t => hypGeod p v t i) s = Real.sinh s * p i + Real.cosh s * v i := by
  have hd : HasDerivAt (fun t => Real.cosh t * p i + Real.sinh t * v i)
      (Real.sinh s * p i + Real.cosh s * v i) s :=
    ((Real.hasDerivAt_cosh s).mul_const (p i)).fun_add ((Real.hasDerivAt_sinh s).mul_const (v i))
  exact hd.deriv

theorem OMA.solution : type_of% @OMA.S_mo_169239.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Unit-speed hyperboloid geodesic
    intro p v hp hp0 hpv hv
    have hcs : ∀ s : ℝ, Real.cosh s ^ 2 - Real.sinh s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq
    refine ⟨fun s => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · unfold mink at hp hpv hv ⊢
      unfold hypGeod
      have := hcs s
      linear_combination Real.cosh s ^ 2 * hp + 2 * Real.cosh s * Real.sinh s * hpv + Real.sinh s ^ 2 * hv - this
    · have hlt : |v 0| < p 0 := mink_v0_lt p v hp hp0 hpv hv
      have hsh : |Real.sinh s| < Real.cosh s := by
        have := hcs s
        have hc : 0 < Real.cosh s := Real.cosh_pos s
        have hsq : Real.sinh s ^ 2 < Real.cosh s ^ 2 := by linarith
        exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq hc.le)
      unfold hypGeod
      have h1 : |Real.sinh s * v 0| < Real.cosh s * p 0 := by
        rw [abs_mul]
        by_cases hv0 : |v 0| = 0
        · rw [hv0, mul_zero]; exact mul_pos (Real.cosh_pos s) hp0
        · calc |Real.sinh s| * |v 0|
              < Real.cosh s * |v 0| :=
                mul_lt_mul_of_pos_right hsh (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hv0))
            _ < Real.cosh s * p 0 := mul_lt_mul_of_pos_left hlt (Real.cosh_pos s)
      linarith [(abs_lt.mp h1).1]
    · ext i; simp [hypGeod]
    · intro i; rw [hypGeod_deriv]; simp
    · intro s
      have heq : (fun i => deriv (fun t => hypGeod p v t i) s) =
          fun i => Real.sinh s * p i + Real.cosh s * v i := funext fun i => hypGeod_deriv p v i s
      rw [heq]
      unfold mink at hp hpv hv ⊢
      have := hcs s
      linear_combination Real.sinh s ^ 2 * hp + 2 * Real.sinh s * Real.cosh s * hpv + Real.cosh s ^ 2 * hv + this
  · -- (2) Lightcone limit of hyperbolic Gauss map
    intro p v hp hp0 hpv hv
    have hlt : |v 0| < p 0 := mink_v0_lt p v hp hp0 hpv hv
    refine ⟨fun i => ?_, ?_, by linarith [(abs_lt.mp hlt).1]⟩
    · have hfun : (fun s : ℝ => 2 * Real.exp (-s) * hypGeod p v s i) =
          fun s : ℝ => (p i + v i) + (p i - v i) * Real.exp (-2 * s) := by
        ext s
        unfold hypGeod
        rw [Real.cosh_eq, Real.sinh_eq]
        have he1 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
        have he2 : Real.exp (-s) * Real.exp (-s) = Real.exp (-2 * s) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination (p i + v i) * he1 + (p i - v i) * he2
      rw [hfun]
      have hlim : Filter.Tendsto (fun s : ℝ => Real.exp (-2 * s)) Filter.atTop (nhds 0) := by
        have hlin : Filter.Tendsto (fun s : ℝ => -2 * s) Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) Filter.tendsto_id
        exact Real.tendsto_exp_atBot.comp hlin
      simpa using (tendsto_const_nhds (x := p i + v i)).add (hlim.const_mul (p i - v i))
    · unfold mink at hp hpv hv ⊢
      linear_combination hp + 2 * hpv + hv
  · -- (3) O+(3,1)-equivariance
    intro L p v hL
    exact ⟨map_add L p v, by rw [← map_add L p v, hL]⟩
  · -- (4) Fuchsian plane p_3 = 0
    intro p hp hp0 hp3
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [mink, hp3]
    · simp [mink]
    · simp [mink] at hp ⊢
      rw [hp3] at hp ⊢; linarith
    · simp [hp3]
  · -- (5) SL_2(C) Mobius derivative
    intro a b c d hdet z hczd
    have hd : HasDerivAt (fun w => (a * w + b) / (c * w + d))
        ((a * (c * z + d) - (a * z + b) * c) / (c * z + d) ^ 2) z := by
      have hnum : HasDerivAt (fun w => a * w + b) a z := by
        simpa using ((hasDerivAt_id z).const_mul a).fun_add (hasDerivAt_const z b)
      have hden : HasDerivAt (fun w => c * w + d) c z := by
        simpa using ((hasDerivAt_id z).const_mul c).fun_add (hasDerivAt_const z d)
      exact hnum.fun_div hden hczd
    rw [hd.deriv]
    congr 1
    linear_combination hdet
