import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1_H1_R1.H3 := by
  intro p e hp ho
  change (∑ i ∈ range (e + 1), p ^ i).factorization 2 =
    if Odd e then (p + 1).factorization 2 + (e + 1).factorization 2 - 1 else 0
  simp only [Nat.factorization_def _ Nat.prime_two]
  split
  next he =>
    have hs : (∑ i ∈ range (e + 1), p ^ i) ≠ 0 :=
      ne_of_gt (sum_pos' (fun i _ => Nat.zero_le _) ⟨0, by simp, by simp⟩)
    have h := padicValNat.pow_two_sub_one hp.one_lt ho.not_two_dvd_nat
      (show e + 1 ≠ 0 by omega) (he.add_odd (by decide : Odd (1 : ℕ)))
    rw [← geom_sum_mul_of_one_le hp.one_lt.le, padicValNat.mul hs
      (Nat.sub_ne_zero_of_lt hp.one_lt)] at h
    omega
  next he =>
    apply padicValNat.eq_zero_of_not_dvd
    apply Odd.not_two_dvd_nat
    rw [odd_sum_iff_odd_card_odd]
    simp only [ho.pow, filter_true, card_range]
    rw [Nat.odd_iff] at he ⊢
    omega
