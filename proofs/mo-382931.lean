import OMAStatements.S_mo_382931
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real

open OMA.S_mo_382931

namespace OMA.P_mo_382931

lemma hasDerivAt_posPart_pow (n : ℕ) (hn : 2 ≤ n) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max (t - 1) 0) ^ n) ((n : ℝ) * (max (x - 1) 0) ^ (n - 1)) x := by
  rcases lt_trichotomy x 1 with hx | rfl | hx
  · have hev : (fun t : ℝ => (max (t - 1) 0) ^ n) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
      have hle : t - 1 ≤ 0 := sub_nonpos.mpr (le_of_lt ht)
      rw [max_eq_right hle, zero_pow (by omega)]
    have h0 : (n : ℝ) * (max (x - 1) 0) ^ (n - 1) = 0 := by
      have hle : x - 1 ≤ 0 := sub_nonpos.mpr (le_of_lt hx)
      rw [max_eq_right hle, zero_pow (by omega), mul_zero]
    rw [h0]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt (fun t : ℝ => (max (t - 1) 0) ^ n) 0 (Set.Iic 1) 1 := by
      refine (hasDerivWithinAt_const (1 : ℝ) (Set.Iic 1) (0 : ℝ)).congr ?_ ?_
      · intro t ht
        have hle : t - 1 ≤ 0 := sub_nonpos.mpr (Set.mem_Iic.mp ht)
        rw [max_eq_right hle, zero_pow (by omega)]
      · simp [zero_pow (by omega : n ≠ 0)]
    have hpow : HasDerivAt (fun t : ℝ => (t - 1) ^ n) ((n : ℝ) * (1 - 1) ^ (n - 1) * 1) 1 :=
      HasDerivAt.pow (HasDerivAt.congr_deriv (HasDerivAt.sub (hasDerivAt_id (1 : ℝ)) (hasDerivAt_const 1 (1 : ℝ))) (sub_zero 1)) n
    have hright : HasDerivWithinAt (fun t : ℝ => (max (t - 1) 0) ^ n) 0 (Set.Ici 1) 1 := by
      have hr : HasDerivWithinAt (fun t : ℝ => (t - 1) ^ n) 0 (Set.Ici 1) 1 := by
        refine hpow.hasDerivWithinAt.congr_deriv ?_
        simp [zero_pow (by omega : n - 1 ≠ 0)]
      refine hr.congr ?_ ?_
      · intro t ht
        have hge : 0 ≤ t - 1 := sub_nonneg.mpr (Set.mem_Ici.mp ht)
        rw [max_eq_left hge]
      · simp
    have hunion : HasDerivWithinAt (fun t : ℝ => (max (t - 1) 0) ^ n) 0 Set.univ 1 := by
      rw [← Set.Iic_union_Ici (a := (1 : ℝ))]
      exact hleft.union hright
    have h0 : (n : ℝ) * (max ((1 : ℝ) - 1) 0) ^ (n - 1) = 0 := by
      simp [zero_pow (by omega : n - 1 ≠ 0)]
    rw [h0]
    exact hasDerivWithinAt_univ.mp hunion
  · have hev : (fun t : ℝ => (max (t - 1) 0) ^ n) =ᶠ[nhds x] fun t => (t - 1) ^ n := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      have hge : 0 ≤ t - 1 := sub_nonneg.mpr (le_of_lt ht)
      rw [max_eq_left hge]
    have hpow : HasDerivAt (fun t : ℝ => (t - 1) ^ n) ((n : ℝ) * (x - 1) ^ (n - 1) * 1) x :=
      HasDerivAt.pow (HasDerivAt.congr_deriv (HasDerivAt.sub (hasDerivAt_id x) (hasDerivAt_const x (1 : ℝ))) (sub_zero 1)) n
    have hge : 0 ≤ x - 1 := sub_nonneg.mpr (le_of_lt hx)
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [max_eq_left hge, mul_one]

lemma hasDerivAt_modelSol (x : ℝ) :
    HasDerivAt modelSol ((max (x - 1) 0) ^ 2 / 2 - 1 / 12) x := by
  have h1 : HasDerivAt (fun t : ℝ => (max (t - 1) 0) ^ 3 / 6)
      (((3 : ℕ) : ℝ) * (max (x - 1) 0) ^ (3 - 1) / 6) x :=
    HasDerivAt.div_const (hasDerivAt_posPart_pow 3 (by omega) x) 6
  have h2 : HasDerivAt (fun t : ℝ => t / 12) (1 / 12) x :=
    HasDerivAt.div_const (hasDerivAt_id x) 12
  refine (HasDerivAt.sub h1 h2).congr_deriv ?_
  change (3 : ℝ) * (max (x - 1) 0) ^ 2 / 6 - 1 / 12 = (max (x - 1) 0) ^ 2 / 2 - 1 / 12
  ring

lemma hasDerivAt_firstDeriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max (t - 1) 0) ^ 2 / 2 - 1 / 12) (max (x - 1) 0) x := by
  have h1 : HasDerivAt (fun t : ℝ => (max (t - 1) 0) ^ 2 / 2)
      (((2 : ℕ) : ℝ) * (max (x - 1) 0) ^ (2 - 1) / 2) x :=
    HasDerivAt.div_const (hasDerivAt_posPart_pow 2 (by omega) x) 2
  refine (HasDerivAt.sub h1 (hasDerivAt_const x (1 / 12 : ℝ))).congr_deriv ?_
  change (2 : ℝ) * (max (x - 1) 0) ^ 1 / 2 - 0 = max (x - 1) 0
  ring

lemma not_differentiableAt_posPart :
    ¬ DifferentiableAt ℝ (fun t : ℝ => max (t - 1) 0) 1 := by
  intro hd
  have hleft : HasDerivWithinAt (fun t : ℝ => max (t - 1) 0) 0 (Set.Iic 1) 1 := by
    refine (hasDerivWithinAt_const (1 : ℝ) (Set.Iic 1) (0 : ℝ)).congr ?_ ?_
    · intro t ht
      exact max_eq_right (sub_nonpos.mpr (Set.mem_Iic.mp ht))
    · simp
  have hright : HasDerivWithinAt (fun t : ℝ => max (t - 1) 0) 1 (Set.Ici 1) 1 := by
    have hlin : HasDerivWithinAt (fun t : ℝ => t - 1) 1 (Set.Ici 1) 1 :=
      HasDerivAt.hasDerivWithinAt
        (HasDerivAt.congr_deriv (HasDerivAt.sub (hasDerivAt_id (1 : ℝ)) (hasDerivAt_const 1 (1 : ℝ))) (sub_zero 1))
    refine hlin.congr ?_ ?_
    · intro t ht
      exact max_eq_left (sub_nonneg.mpr (Set.mem_Ici.mp ht))
    · simp
  have hdl : deriv (fun t : ℝ => max (t - 1) 0) 1 = 0 := by
    have h1 := hd.hasDerivAt.hasDerivWithinAt (s := Set.Iic 1) |>.derivWithin
      (uniqueDiffWithinAt_Iic 1)
    have h2 := hleft.derivWithin (uniqueDiffWithinAt_Iic 1)
    rw [← h1, h2]
  have hdr : deriv (fun t : ℝ => max (t - 1) 0) 1 = 1 := by
    have h1 := hd.hasDerivAt.hasDerivWithinAt (s := Set.Ici 1) |>.derivWithin
      (uniqueDiffWithinAt_Ici 1)
    have h2 := hright.derivWithin (uniqueDiffWithinAt_Ici 1)
    rw [← h1, h2]
  have h01 : (0 : ℝ) = 1 := hdl.symm.trans hdr
  norm_num at h01

end OMA.P_mo_382931

theorem OMA.solution : type_of% @OMA.S_mo_382931.main := by
  have h3 := OMA.P_mo_382931.hasDerivAt_modelSol
  have h4 := OMA.P_mo_382931.hasDerivAt_firstDeriv
  have hderiv1 : deriv modelSol = fun t : ℝ => (max (t - 1) 0) ^ 2 / 2 - 1 / 12 := by
    funext x
    exact (h3 x).deriv
  have hderiv2 : deriv (deriv modelSol) = fun t : ℝ => max (t - 1) 0 := by
    rw [hderiv1]
    funext x
    exact (h4 x).deriv
  refine ⟨?_, ?_, h3, h4, ?_, ?_⟩
  · unfold modelSol; norm_num
  · unfold modelSol; norm_num
  · intro x
    rw [hderiv2]
    exact neg_add_cancel (max (x - 1) 0)
  · rw [hderiv2]
    exact OMA.P_mo_382931.not_differentiableAt_posPart
