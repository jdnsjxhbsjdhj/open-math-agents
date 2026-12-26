import OMAReductions.R_oeis_a374613_R1
open Finset Nat

-- Proof of step H2 of reductions/oeis-a374613.R1.lean (elementary; does not use H1).
-- Credit: @m-miyawaki-m

theorem OMA.solution : OMA.R_oeis_a374613_R1.H2 := by
  intro m hm
  have hi : (Set.ofPred Nat.Prime).Infinite := infinite_setOfPred_prime
  let p := nth Nat.Prime m
  let q := nth Nat.Prime (m + 1)
  have hpmod : p ≡ 1 [MOD 15] :=
    hm _ (mem_image.2 ⟨m, mem_Ico.2 ⟨le_rfl, by omega⟩, rfl⟩)
  have hqmod : q ≡ 1 [MOD 15] :=
    hm _ (mem_image.2 ⟨m + 1, mem_Ico.2 ⟨by omega, by omega⟩, rfl⟩)
  have hpq : p < q := nth_strictMono hi (by omega)
  have hge : 2 < p + q := by
    have := (nth_mem_of_infinite hi m).two_le
    omega
  have hdvd : 3 ∣ 2 * (p + q) - 1 ∧ 5 ∣ 2 * (p + q) + 1 := by
    unfold Nat.ModEq at hpmod hqmod
    omega
  refine ⟨p, rfl, nth_mem_of_infinite hi m, q, nth_mem_of_infinite hi (m + 1),
    hpq, ?_, ?_, ?_⟩
  · intro r hr1 hr2 hrp
    obtain ⟨n, rfl⟩ := subset_range_nth hrp
    have hmn : m < n := (nth_lt_nth hi).mp hr1
    have hnm : n < m + 1 := (nth_lt_nth hi).mp hr2
    omega
  · intro hp
    have := hp.eq_one_or_self_of_dvd 3 hdvd.1
    omega
  · intro hp
    have := hp.eq_one_or_self_of_dvd 5 hdvd.2
    omega
