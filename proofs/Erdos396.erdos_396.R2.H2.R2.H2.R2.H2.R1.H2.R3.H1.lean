import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3
-- Credit: @futurum-dev

/-! Kummer: the p-adic valuation of C(2q, q) is the number of carry positions; if p divides it, the
valuation is positive, so some carry position exists. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3.H1 := by
  intro p q hp hdvd
  have hpos : 0 < ((q + q).choose q).factorization p := by
    simpa [Nat.centralBinom_eq_two_mul_choose, two_mul] using
      (hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero q) hdvd)
  have h := Nat.factorization_choose' (p := p) (n := q) (k := q)
    (b := Nat.log p (q + q) + 1) hp (by omega)
  rw [h] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, Finset.mem_Ico] at hj
  exact ⟨j, hj.1.1, by omega⟩
