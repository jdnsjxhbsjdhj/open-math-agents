import OMAReductions.R_oeis_a175527_R1_H2_R1
import Mathlib

open Filter Topology Finset

private lemma list_sum_eq_fin_sum (l : List ℝ) :
    l.sum = ∑ j : Fin l.length, l.get j := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, ih]
    exact (Fin.sum_univ_succ (fun j : Fin (xs.length + 1) => (x :: xs).get j)).symm

private lemma sum_eq_sum_mod (l : List ℝ) (b : ℕ) (hb : 0 < b) :
    l.sum = ∑ r ∈ range b, ∑ j : Fin l.length, if j.val % b = r then l.get j else 0 := by
  rw [list_sum_eq_fin_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmem : j.val % b ∈ range b := Finset.mem_range.mpr (Nat.mod_lt j.val hb)
  simp [hmem]

theorem OMA.solution : OMA.R_oeis_a175527_R1_H2_R1.H1 := by
  intro w ⟨C, hC, hev⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖(w n).sum / (n : ℝ)‖ ≤ Real.sqrt (C * (Real.sqrt (n : ℝ) + 1) / (n : ℝ)) := by
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let b : ℕ := n.sqrt + 1
    have hb_pos : 0 < b := Nat.succ_pos _
    have hsum : (w n).sum = ∑ r ∈ range b,
        ∑ j : Fin (w n).length, if j.val % b = r then (w n).get j else 0 :=
      sum_eq_sum_mod (w n) b hb_pos
    have hcs : ((w n).sum) ^ 2 ≤
        (b : ℝ) * ∑ r ∈ range b,
          (∑ j : Fin (w n).length, if j.val % b = r then (w n).get j else 0) ^ 2 := by
      rw [hsum]
      simpa using sq_sum_le_card_mul_sum_sq (s := range b)
        (f := fun r => ∑ j : Fin (w n).length, if j.val % b = r then (w n).get j else 0)
    have hsq1 : ((w n).sum) ^ 2 ≤ (b : ℝ) * (C * (n : ℝ)) :=
      hcs.trans (mul_le_mul_of_nonneg_left hn (by positivity))
    have hsqrt_le : (n.sqrt : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      rw [sq]
      exact_mod_cast Nat.sqrt_le n
    have hb_le : (b : ℝ) ≤ Real.sqrt (n : ℝ) + 1 := by
      dsimp [b]
      push_cast
      linarith
    have hsq2 : ((w n).sum / (n : ℝ)) ^ 2 ≤ C * (Real.sqrt (n : ℝ) + 1) / (n : ℝ) := by
      rw [div_pow]
      have hnum : ((w n).sum) ^ 2 ≤ C * (Real.sqrt (n : ℝ) + 1) * (n : ℝ) := by
        calc ((w n).sum) ^ 2 ≤ (b : ℝ) * (C * (n : ℝ)) := hsq1
          _ ≤ (Real.sqrt (n : ℝ) + 1) * (C * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hb_le (by positivity)
          _ = C * (Real.sqrt (n : ℝ) + 1) * (n : ℝ) := by ring
      calc ((w n).sum) ^ 2 / (n : ℝ) ^ 2
          ≤ (C * (Real.sqrt (n : ℝ) + 1) * (n : ℝ)) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = C * (Real.sqrt (n : ℝ) + 1) / (n : ℝ) := by
            field_simp [hn_pos.ne']
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq2
  have hrhs : Tendsto (fun n : ℕ => Real.sqrt (C * (Real.sqrt (n : ℝ) + 1) / (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => C / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsum_lim : Tendsto (fun n : ℕ => C / Real.sqrt (n : ℝ) + C / (n : ℝ)) atTop (𝓝 0) := by
      simpa using h1.add h2
    have hinner : Tendsto (fun n : ℕ => C * (Real.sqrt (n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
      refine hsum_lim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt hn_pos.le
      have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [hn_pos.ne', hsn_ne]
      nlinarith [hsq]
    have hsq0 := (Real.continuous_sqrt.tendsto 0).comp hinner
    rw [Real.sqrt_zero] at hsq0
    exact hsq0
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hrhs
