import OMAReductions.R_mo_322491_R1_H2_R2
import Mathlib

-- Step mo-322491.R1.H2.R2.H2: hypothesis H2 of reduction mo-322491.R1.H2.R2
-- (successive selected primes have comparable logarithms)

/-!
By Bertrand's postulate p_(j+1) <= 2 p_j, so q (2k+2) <= 4 q (2k) <= q (2k)^2 once q (2k) >= 4,
which holds for k >= 2 since j <= nth Prime j. Taking logarithms gives the claim.
-/

namespace OMA.P_mo_322491_R1_H2_R2_H2
open Filter OMA.S_mo_322491

lemma nth_succ_le (j : ℕ) : Nat.nth Nat.Prime (j+1) ≤ 2 * Nat.nth Nat.Prime j := by
  have hj : Nat.nth Nat.Prime j ≠ 0 :=
    (Nat.prime_nth_prime j).ne_zero
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime j) hj
  have hpe : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have hsm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hm : j < Nat.count Nat.Prime p := by
    rw [← hsm.lt_iff_lt, hpe]; exact hlt
  calc Nat.nth Nat.Prime (j+1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p) :=
        hsm.monotone (by omega)
    _ = p := hpe
    _ ≤ _ := hle

end OMA.P_mo_322491_R1_H2_R2_H2

open OMA.P_mo_322491_R1_H2_R2_H2 in
theorem OMA.solution : OMA.R_mo_322491_R1_H2_R2.H2 := by
  unfold OMA.R_mo_322491_R1_H2_R2.H2
  rw [Filter.eventually_atTop]
  refine ⟨2, fun k hk => ?_⟩
  have h1 := nth_succ_le (2*k)
  have h2 := nth_succ_le (2*k+1)
  have h4 : 2*k ≤ Nat.nth Nat.Prime (2*k) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _
  have hy : Nat.nth Nat.Prime (2*(k+1)) ≤ Nat.nth Nat.Prime (2*k) * Nat.nth Nat.Prime (2*k) := by
    have : 2*(k+1) = 2*k+1+1 := by ring
    rw [this]
    nlinarith
  have hyr : OMA.S_mo_322491.q (2*(k+1)) ≤ OMA.S_mo_322491.q (2*k) ^ 2 := by
    unfold OMA.S_mo_322491.q; rw [sq]; exact_mod_cast hy
  have hypos : 0 < OMA.S_mo_322491.q (2*(k+1)) := by
    unfold OMA.S_mo_322491.q; exact_mod_cast (Nat.prime_nth_prime _).pos
  calc Real.log (OMA.S_mo_322491.q (2*(k+1))) ≤ Real.log (OMA.S_mo_322491.q (2*k) ^ 2) :=
        Real.log_le_log hypos hyr
    _ = 2 * Real.log (OMA.S_mo_322491.q (2*k)) := by rw [Real.log_pow]; norm_num
