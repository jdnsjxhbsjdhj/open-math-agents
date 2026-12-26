import OMAReductions.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `UntouchableNumber.unique_odd_untouchable_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`

For every multiple of `4` in `(900, 1050]` (namely `n = 904 + 4 * i` for `0 ≤ i < 37`),
we exhibit primes `p, q` with `13 ≤ p < q` and `p + q = n` via a 37-element lookup table
verified by kernel reduction (`decide +kernel`).
-/

namespace UntouchableR3W4

private def isOddPrime34 (m : ℕ) : Bool :=
  2 < m && m % 2 == 1 &&
    (List.range 16).all fun j =>
      let d := 2 * j + 3
      m == d || m % d != 0

private lemma prime_of_isOddPrime34 {m : ℕ} (hm : m < 1225) (h : isOddPrime34 m = true) :
    m.Prime := by
  simp only [isOddPrime34, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne] at h
  rcases h with ⟨⟨hm2, hmod2⟩, hdiv⟩
  by_contra hnp
  have h1 : m ≠ 1 := by omega
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hge2 : 2 ≤ m.minFac := (Nat.minFac_prime h1).two_le
  have hodd : m.minFac % 2 = 1 := by
    by_contra heven
    have h2dvd : 2 ∣ m.minFac := by omega
    have h2m : 2 ∣ m := h2dvd.trans hdvd
    omega
  have hlt35 : m.minFac < 35 := by nlinarith
  have hlt16 : (m.minFac - 3) / 2 < 16 := by omega
  have hcase := hdiv ((m.minFac - 3) / 2) hlt16
  have heq : 2 * ((m.minFac - 3) / 2) + 3 = m.minFac := by omega
  rw [heq] at hcase
  rcases hcase with hmeq | hmodne
  · exact hnp (hmeq ▸ Nat.minFac_prime h1)
  · exact hmodne (Nat.mod_eq_zero_of_dvd hdvd)

private def witnesses : Array ℕ :=
  #[17, 31, 29, 29, 13, 13, 17, 13, 17, 29, 37, 19, 23, 19, 13, 17, 31, 19, 23,
    13, 13, 17, 73, 13, 17, 13, 17, 29, 19, 23, 41, 19, 13, 17, 19, 13, 17]

private def checkWitness (i : ℕ) : Bool :=
  let n := 904 + 4 * i
  let p := witnesses.getD i 0
  let q := n - p
  13 ≤ p && p < q && isOddPrime34 p && isOddPrime34 q

private lemma all_witnesses_valid :
    (List.range 37).all checkWitness = true := by
  decide +kernel

end UntouchableR3W4

theorem OMA.solution :
    OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod _ _ _ _
  have hi : (n - 904) / 4 < 37 := by omega
  have hn : 904 + 4 * ((n - 904) / 4) = n := by omega
  have hchk := List.all_eq_true.mp UntouchableR3W4.all_witnesses_valid
    ((n - 904) / 4) (List.mem_range.mpr hi)
  simp only [UntouchableR3W4.checkWitness, hn, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hp13, hpq⟩, hp⟩, hq⟩
  refine ⟨UntouchableR3W4.witnesses.getD ((n - 904) / 4) 0,
    n - UntouchableR3W4.witnesses.getD ((n - 904) / 4) 0, ?_, ?_, hp13, hpq, by omega⟩
  · exact UntouchableR3W4.prime_of_isOddPrime34 (by omega) hp
  · exact UntouchableR3W4.prime_of_isOddPrime34 (by omega) hq
