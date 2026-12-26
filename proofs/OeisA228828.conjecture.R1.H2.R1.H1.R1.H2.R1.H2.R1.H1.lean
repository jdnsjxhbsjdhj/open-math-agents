import OMAReductions.R_OeisA228828_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `OeisA228828.conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1`

We witness `X = 11` and `n = 12 ∈ Finset.Ioc 11 22`, for which `Nat.log 2 11 = 3`
(so `11 / (4 * Nat.log 2 11) = 0`) and `12 ^ 2 + Nat.primeCounting 12 = 149` is prime
with `minFac 149 = 149 > 11`.
-/

theorem OMA.solution : OMA.R_OeisA228828_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro B _ hB
  refine ⟨11, by omega, ?_⟩
  have hlog : Nat.log 2 11 = 3 := by
    rw [Nat.log_eq_iff (by norm_num)]
    norm_num
  have hzero : 11 / (4 * Nat.log 2 11) = 0 := by
    rw [hlog]
  rw [hzero]
  refine Finset.card_pos.mpr ⟨12, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Ioc]
  refine ⟨by omega, ?_⟩
  have hpc : Nat.primeCounting 12 = 5 := by decide
  rw [hpc]
  have hp : Nat.Prime 149 := by norm_num
  have h149 : 12 ^ 2 + 5 = 149 := by norm_num
  rw [h149, hp.minFac_eq]
  omega
