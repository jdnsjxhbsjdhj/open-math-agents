import OMAReductions.R_Erdos430_erdos_430_R1_H1_R1_H1_R1
import Mathlib.Tactic.Linarith

open Filter

theorem OMA.solution : OMA.R_Erdos430_erdos_430_R1_H1_R1_H1_R1.H2 := by
  refine eventually_atTop.mpr ⟨1000000, fun c hc D hD => ?_⟩
  set s := c.sqrt
  set t := D.sqrt
  have hs : 1000 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_le : s * s ≤ c := Nat.sqrt_le c
  have hc_lt : c < (s + 1) * (s + 1) := Nat.lt_succ_sqrt c
  have ht_le : t * t ≤ D := Nat.sqrt_le D
  have h2t : 2 * t ≤ 3 * s := by
    nlinarith
  refine ⟨by omega, fun d _ hd => ?_⟩
  have hq : 32 * (s / 32) ≤ s := Nat.mul_div_le s 32
  have hd_le : d ≤ 2 * s := by omega
  refine ⟨by nlinarith, by nlinarith⟩
