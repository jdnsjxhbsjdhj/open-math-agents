import OMAReductions.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `oeis-a144590.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`

We prove that for every prime `p` with `1600 < p ≤ 1750` such that neither `p - 2` nor
`p - 6` is prime, there exist a prime `q` and a positive integer `j` satisfying
`q + j * (j + 1) = p`.

Because `1750 < 42 ^ 2 = 1764`, primality on `(41, 1764)` is decided by trial division by `2`
and odd integers up to `41`. We prove this equivalence (`isPrime42_iff`) and verify all `150`
values `p ∈ [1601, 1750]` with explicit `j` witnesses for the `10` qualifying primes via
`decide +kernel`.
-/

namespace OMA.P_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

/-- Checks that no odd integer `2 * k + 3` with `k < m` divides `n`. -/
def noDivOdd (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => decide (n % (2 * k + 3) ≠ 0) && noDivOdd n k

theorem noDivOdd_eq_true (n m : ℕ) :
    noDivOdd n m = true ↔ ∀ k < m, n % (2 * k + 3) ≠ 0 := by
  induction m with
  | zero => simp [noDivOdd]
  | succ m ih =>
    simp only [noDivOdd, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hm, hlt⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact hlt k hk
      · exact hm
    · intro h
      exact ⟨h m (Nat.lt_succ_self m), fun k hk => h k (Nat.lt_succ_of_lt hk)⟩

/-- Trial-division primality test exact on `(41, 1764)`. -/
def isPrime42 (n : ℕ) : Bool :=
  decide (n % 2 ≠ 0) && noDivOdd n 20

theorem isPrime42_iff (n : ℕ) (hlo : 41 < n) (hhi : n < 1764) :
    isPrime42 n = true ↔ n.Prime := by
  simp only [isPrime42, Bool.and_eq_true, decide_eq_true_eq, noDivOdd_eq_true]
  constructor
  · rintro ⟨hodd, hnd⟩
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hmp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
    have hdvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
    have hle : Nat.minFac n ≤ 41 := by nlinarith
    rcases hmp.eq_two_or_odd with h2 | h1
    · rw [h2] at hdvd
      exact hodd (Nat.mod_eq_zero_of_dvd hdvd)
    · have hge3 : 3 ≤ Nat.minFac n := by
        have := hmp.two_le
        omega
      have hk : (Nat.minFac n - 3) / 2 < 20 := by omega
      have heq : 2 * ((Nat.minFac n - 3) / 2) + 3 = Nat.minFac n := by omega
      have hmod := hnd _ hk
      rw [heq] at hmod
      exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    refine ⟨?_, ?_⟩
    · intro hmod
      have h2dvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
    · intro k hk hmod
      have hdvd : 2 * k + 3 ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd (2 * k + 3) hdvd with h | h <;> omega

/-- Explicit `j` witness for each qualifying prime `p ∈ [1601, 1750]`. -/
def witnessJ (p : ℕ) : ℕ :=
  match p with
  | 1601 | 1637 | 1667 | 1693 | 1697 => 5
  | 1657 | 1741 => 4
  | 1709 | 1721 | 1733 => 3
  | _ => 0

/-- Decidable check for a single `p ∈ [1601, 1750]`. -/
def checkP (p : ℕ) : Bool :=
  !isPrime42 p || isPrime42 (p - 2) || isPrime42 (p - 6) ||
    (let j := witnessJ p
     decide (0 < j) && decide (j * (j + 1) + 41 < p) && isPrime42 (p - j * (j + 1)))

theorem checkRange : (List.range' 1601 150).all checkP = true := by decide +kernel

end OMA.P_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution :
    OMA.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp hp2 hp6
  have hmem : p ∈ List.range' 1601 150 := by
    rw [List.mem_range']
    exact ⟨p - 1601, by omega, by omega⟩
  have hchk := List.all_eq_true.mp checkRange p hmem
  have hp_t : isPrime42 p = true := (isPrime42_iff p (by omega) (by omega)).mpr hp
  have hp2_f : isPrime42 (p - 2) = false := by
    cases h : isPrime42 (p - 2)
    · rfl
    · exact absurd ((isPrime42_iff (p - 2) (by omega) (by omega)).mp h) hp2
  have hp6_f : isPrime42 (p - 6) = false := by
    cases h : isPrime42 (p - 6)
    · rfl
    · exact absurd ((isPrime42_iff (p - 6) (by omega) (by omega)).mp h) hp6
  simp only [checkP, hp_t, hp2_f, hp6_f, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hjpos, hbound⟩, hq_t⟩
  refine ⟨p - witnessJ p * (witnessJ p + 1), witnessJ p, ?_, hjpos, by omega⟩
  exact (isPrime42_iff _ (by omega) (by omega)).mp hq_t
