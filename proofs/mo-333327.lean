import OMAStatements.S_mo_333327
import Mathlib

namespace OMA_Helpers
open UnitAddTorus MeasureTheory

lemma coeff_mono {d : ℕ} (k m : Fin d → ℤ) :
    mFourierCoeff (mFourier k) m = if m = k then (1 : ℂ) else 0 := by
  classical
  rw [← mFourierCoeff_toLp, ← mFourierBasis_repr]
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin d))) m k
  rw [HilbertBasis.repr_apply_apply, coe_mFourierBasis]
  exact h

lemma coeff_add {d : ℕ} (f g : C(UnitAddTorus (Fin d), ℂ)) (m : Fin d → ℤ) :
    mFourierCoeff (f + g : C(UnitAddTorus (Fin d), ℂ)) m
      = mFourierCoeff f m + mFourierCoeff g m := by
  rw [← mFourierCoeff_toLp, ← mFourierCoeff_toLp, ← mFourierCoeff_toLp,
    ← mFourierBasis_repr, ← mFourierBasis_repr, ← mFourierBasis_repr, map_add, map_add]
  rfl

lemma neg_arg {d : ℕ} (n : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    mFourier n (-x) = mFourier (-n) x := by
  simp [mFourier]

lemma at_zero {d : ℕ} (n : Fin d → ℤ) : mFourier n (0 : UnitAddTorus (Fin d)) = 1 := by
  simp [mFourier]

end OMA_Helpers

open UnitAddTorus OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_333327.main := by
  classical
  intro d n
  refine ⟨?_, ?_, ?_⟩
  · intro f hf γ
    have hc : ∀ k, mFourierCoeff f k = if k = -n then (1 : ℂ) else 0 := by
      intro k
      have h := hf (-k)
      simp only [OMA.S_mo_333327.trChar, neg_neg] at h
      rw [h]
      simp only [neg_eq_iff_eq_neg]
    have hs : Summable (mFourierCoeff f) := by
      apply summable_of_ne_finset_zero (s := {-n})
      intro b hb
      rw [hc, if_neg (by simpa using hb)]
    have h1 := hasSum_mFourier_series_apply_of_summable hs γ
    have h2 := hasSum_single (f := fun i => mFourierCoeff f i • mFourier i γ) (-n)
      (by intro b hb; simp [hc, hb])
    rw [h1.unique h2, hc, neg_arg]
    simp
  · intro f hf h1 γ
    have hv : ∀ z, f z = f 0 * mFourier (-n) z := by
      intro z
      have h := hf z 0
      rw [add_zero, neg_arg] at h
      rw [h, mul_comm]
    have h2 : mFourierCoeff f (-n) = f 0 * mFourierCoeff (mFourier (-n)) (-n) := by
      unfold mFourierCoeff
      rw [← MeasureTheory.integral_const_mul]
      congr 1
      ext t
      rw [hv t]
      simp only [smul_eq_mul]
      ring
    have h3 : mFourierCoeff f (-n) = 1 := h1
    rw [h3, coeff_mono, if_pos rfl, mul_one] at h2
    rw [hv, ← h2, one_mul, neg_arg]
  · intro hd
    have hne : -n ≠ -n + 1 := by
      intro h
      have := congrFun h ⟨0, hd⟩
      simp at this
    refine ⟨mFourier (-n) + mFourier (-n + 1), ?_, 0, ?_⟩
    · unfold OMA.S_mo_333327.trChar
      rw [coeff_add, coeff_mono, coeff_mono, if_pos rfl, if_neg hne, add_zero]
    · rw [neg_zero, ContinuousMap.add_apply, at_zero, at_zero, at_zero]
      norm_num
