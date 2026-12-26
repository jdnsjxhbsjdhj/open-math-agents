import OMAStatements.S_mo_281013
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology OMA.S_mo_281013
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_281013.main := by
  intro M H _ _ _ _ _ b φ eigen R K hc hs he hp
  have inj : Function.Injective R := by
    intro x y h
    apply hp
    intro i
    apply mul_left_cancel₀ (Real.exp_pos (-(eigen i)/2)).ne'
    rw [← he, ← he, h]
  have delta (x y : M) : dist (R x) (R y)^2 = K x x - 2*K x y + K y y := by
    rw [dist_eq_norm, norm_sub_sq_real, hs, hs, hs, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  have hr : Continuous R := by
    rw [continuous_iff_continuousAt]
    intro x
    have d : Continuous (fun y => dist (R y) (R x)^2) := by
      simp_rw [delta]
      exact ((hc.comp (continuous_id.prodMk continuous_id)).sub
        (continuous_const.mul (hc.comp (continuous_id.prodMk continuous_const)))).add
        continuous_const
    have t := (d.sqrt).tendsto x
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.sqrt_sq dist_nonneg, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sqrt_zero] using t
  have factor (i : ℕ) :
      Real.exp (-(eigen i)) = Real.exp (-(eigen i)/2) * Real.exp (-(eigen i)/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨hr.isClosedEmbedding inj, ?_, ?_, ?_⟩
  · intro x y
    rw [hs, ← b.tsum_inner_mul_inner]
    refine tsum_congr fun i => ?_
    rw [real_inner_comm (b i) (R x), he, he, factor]
    ring
  · intro x y
    refine ⟨delta x y, ?_⟩
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner]
    refine tsum_congr fun i => ?_
    rw [real_inner_comm (b i) (R x - R y), inner_sub_right, he, he, factor]
    ring
  · intro hom x y
    obtain ⟨T,ht,hk⟩ := hom x y
    have hy := hk x x
    rw [ht] at hy
    refine ⟨by linarith [delta x y], ?_⟩
    intro hne
    have hd := dist_pos.mpr (inj.ne hne)
    nlinarith [delta x y]
