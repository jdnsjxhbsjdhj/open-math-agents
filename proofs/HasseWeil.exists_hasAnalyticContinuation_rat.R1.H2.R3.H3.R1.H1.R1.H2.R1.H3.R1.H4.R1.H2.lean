import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge

/-!
# Semistability along a progression

The resultant is an integral polynomial combination of the two invariants.
On its multiples the Bézout relation at zero therefore lifts to one at the
specialised point. A second factor, larger than the absolute discriminant
at zero, excludes singular fibres on the entire progression.
-/

open Polynomial

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro f g hg hr hzero hcop
  let d := f.resultant g
  let N := (g.eval 0).natAbs + 1
  have hd : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr
  refine ⟨d.natAbs * N, mul_ne_zero hd (Nat.succ_ne_zero _), ?_⟩
  intro t ht
  rw [Nat.cast_mul, Int.natCast_natAbs] at ht
  have hdt : d ∣ t := ((dvd_abs d d).mpr (dvd_refl d)).trans ((dvd_mul_right _ _).trans ht)
  have hmod (p : ℤ[X]) : t ∣ p.eval t - p.eval 0 := by
    simpa only [sub_zero] using sub_dvd_eval_sub t 0 p
  constructor
  · intro hz
    have hn : (N : ℤ) ∣ g.eval t - g.eval 0 :=
      ((dvd_mul_left _ _).trans ht).trans (hmod g)
    rw [hz, zero_sub, dvd_neg] at hn
    have hle := Int.natAbs_le_of_dvd_ne_zero hn hzero
    rw [Int.natAbs_natCast] at hle
    exact Nat.not_succ_le_self _ hle
  · obtain ⟨p, q, _, _, he⟩ :=
      exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inr hg)
    have hev : f.eval t * p.eval t + g.eval t * q.eval t = d := by
      simpa only [eval_add, eval_mul, eval_C] using congrArg (eval t) he
    obtain ⟨u, v, hbez⟩ := hcop
    have hlin : d ∣ u * f.eval t + v * g.eval t - 1 := by
      rw [← hbez, add_sub_add_comm, ← mul_sub, ← mul_sub]
      exact dvd_add (dvd_mul_of_dvd_right (hdt.trans (hmod f)) _)
        (dvd_mul_of_dvd_right (hdt.trans (hmod g)) _)
    obtain ⟨k, hk⟩ := hlin
    refine ⟨u - k * p.eval t, v - k * q.eval t, ?_⟩
    linear_combination hk - k * hev
