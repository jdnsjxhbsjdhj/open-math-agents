import OMAStatements.S_mo_5137
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_5137.main := by
  refine ⟨?_, ?_⟩
  · intro M _ μ _ s gradSq psiSq s0 hg hp hsp hp2 hg0 hp0 hs h
    have hG : 0 ≤ ∫ x, gradSq x ∂μ := integral_nonneg hg0
    have hB : 0 ≤ ∫ x, psiSq x ∂μ := integral_nonneg hp0
    have hA : 0 ≤ ∫ x, psiSq x ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
    have hS : s0 * ∫ x, psiSq x ∂μ ≤ ∫ x, s x * psiSq x ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono (hp.const_mul s0) hsp
        (fun x => mul_le_mul_of_nonneg_right (hs x) (hp0 x))
    have hV : 0 ≤ μ.real Set.univ := measureReal_nonneg
    have hQ : -(2 * s0) * ∫ x, psiSq x ∂μ ≤
        ∫ x, psiSq x ^ 2 ∂μ + s0 ^ 2 * μ.real Set.univ := by
      have h1 : ∫ x, (psiSq x ^ 2 + s0 ^ 2) ∂μ =
          ∫ x, psiSq x ^ 2 ∂μ + s0 ^ 2 * μ.real Set.univ := by
        rw [integral_add hp2 (integrable_const _), integral_const, smul_eq_mul, mul_comm (s0 ^ 2)]
      rw [← h1, ← integral_const_mul]
      refine integral_mono (hp.const_mul _) (hp2.add (integrable_const _)) (fun x => ?_)
      show -(2 * s0) * psiSq x ≤ psiSq x ^ 2 + s0 ^ 2
      nlinarith [sq_nonneg (psiSq x + s0)]
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have := mul_nonneg h0 hB
      constructor <;> linarith
    · have := mul_nonneg (sq_nonneg s0) hV
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  · intro s0 h0
    have hd : ∀ t : ℝ, 0 ≤ t → 0 < 1 - (2 / 3 : ℝ) * s0 * t := by
      intro t ht
      nlinarith [mul_nonneg (neg_nonneg.mpr h0.le) ht]
    have hneg : ∀ t : ℝ, 0 ≤ t → OMA.S_mo_5137.ricciBarrier s0 t < 0 :=
      fun t ht => div_neg_of_neg_of_pos h0 (hd t ht)
    have hmono : StrictMonoOn (OMA.S_mo_5137.ricciBarrier s0) (Set.Ici 0) := by
      intro x hx y hy hxy
      unfold OMA.S_mo_5137.ricciBarrier
      rw [div_lt_div_iff₀ (hd x hx) (hd y hy)]
      nlinarith [mul_pos (mul_pos_of_neg_of_neg h0 h0) (sub_pos.mpr hxy)]
    refine ⟨by simp [OMA.S_mo_5137.ricciBarrier], fun t ht => ⟨hneg t ht, ?_⟩, hmono, ?_⟩
    · have hne := (hd t ht).ne'
      have h1 : HasDerivAt (fun t : ℝ => 1 - (2 / 3 : ℝ) * s0 * t) (-((2 / 3 : ℝ) * s0)) t := by
        simpa using ((hasDerivAt_id t).const_mul ((2 / 3 : ℝ) * s0)).const_sub 1
      have h2 := (hasDerivAt_const t s0).div h1 hne
      have h3 : (2 / 3 : ℝ) * (OMA.S_mo_5137.ricciBarrier s0 t) ^ 2 =
          (0 * (1 - (2 / 3 : ℝ) * s0 * t) - s0 * (-((2 / 3 : ℝ) * s0))) /
            (1 - (2 / 3 : ℝ) * s0 * t) ^ 2 := by
        unfold OMA.S_mo_5137.ricciBarrier
        rw [div_pow]
        ring
      rw [h3]
      exact h2
    · intro x hx y hy hxy
      have h1 := hmono hx hy hxy
      have h2 := hneg x hx
      have h3 := hneg y hy
      show (OMA.S_mo_5137.ricciBarrier s0 y) ^ 2 < (OMA.S_mo_5137.ricciBarrier s0 x) ^ 2
      nlinarith
