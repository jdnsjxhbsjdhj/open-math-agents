import OMAReductions.R_oeis_a060003_R1_H1_R1

/-!
# Proof of `oeis-a060003.R1.H1.R1.H1`

Every odd natural number `n ≤ 300` outside `{1, 3, 17, 137, 227}` can be written as
`n = p + 2 * k ^ 2` with `p` prime and `k ≥ 1`.

We store an array `ks` of length 150 giving a witness `k` for each odd `n = 2 * i + 1 ≤ 299`
(with `0` at the five exceptions). For each non-exception, we verify via a binary-split
`decide +kernel` check that `1 ≤ k`, `2 * k * k < n`, and `p = n - 2 * k * k` passes a
trial-division primality test up to `17` (sufficient since `p ≤ 300 < 19 ^ 2`).
-/

namespace OMA.P_oeis_a060003_R1_H1_R1_H1

private def noDivOdd (p : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let d := 2 * j + 3
    (p == d || p % d != 0) && noDivOdd p j

private lemma noDivOdd_spec (p : ℕ) :
    ∀ m j, noDivOdd p m = true → j < m → p = 2 * j + 3 ∨ p % (2 * j + 3) ≠ 0
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, j, h, hj => by
    simp only [noDivOdd, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact noDivOdd_spec p m j h.2 hlt
    · exact h.1

private def isPrime300 (p : ℕ) : Bool :=
  decide (3 ≤ p) && decide (p ≤ 300) && (p % 2 != 0) && noDivOdd p 8

private lemma isPrime300_spec (p : ℕ) (h : isPrime300 p = true) : p.Prime := by
  simp only [isPrime300, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨hp3, hp300⟩, hp2⟩, hnodiv⟩ := h
  by_contra hnp
  have hp1 : p ≠ 1 := by omega
  have hq_prime : p.minFac.Prime := Nat.minFac_prime hp1
  have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hq_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hq2 : p.minFac ≠ 2 := by
    intro h2
    rw [h2] at hq_dvd
    omega
  have hq_ge3 : 3 ≤ p.minFac := by
    have := hq_prime.two_le
    omega
  have hq_odd : p.minFac % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p.minFac with hev | hodd
    · exfalso
      have h2dvd : 2 ∣ p.minFac := Nat.dvd_of_mod_eq_zero hev
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_prime).mp h2dvd
      exact hq2 this.symm
    · exact hodd
  have hq_le17 : p.minFac ≤ 17 := by nlinarith
  let j := (p.minFac - 3) / 2
  have hj_lt : j < 8 := by omega
  have hq_eq : p.minFac = 2 * j + 3 := by omega
  have hres := noDivOdd_spec p 8 j hnodiv hj_lt
  rw [← hq_eq] at hres
  rcases hres with hpeq | hmod
  · nlinarith
  · exact hmod (Nat.mod_eq_zero_of_dvd hq_dvd)

private def ks : Array ℕ := #[
  0, 0, 1, 1, 1, 2, 1, 1, 0, 1, 1, 3, 1, 2, 3,
  1, 1, 3, 2, 1, 3, 1, 1, 3, 1, 2, 5, 1, 5, 3,
  1, 1, 3, 2, 1, 3, 1, 1, 3, 2, 1, 6, 1, 2, 3,
  1, 4, 6, 2, 1, 3, 1, 1, 3, 1, 1, 6, 1, 2, 3,
  2, 5, 3, 3, 1, 3, 1, 2, 0, 1, 1, 6, 2, 2, 3,
  1, 1, 3, 2, 1, 6, 4, 1, 3, 1, 2, 6, 1, 5, 6,
  1, 1, 3, 2, 2, 3, 1, 1, 3, 1, 1, 6, 2, 2, 3,
  3, 1, 3, 3, 2, 6, 4, 1, 0, 1, 1, 9, 1, 2, 6,
  1, 1, 3, 2, 2, 3, 1, 4, 3, 1, 4, 6, 1, 8, 3,
  1, 1, 3, 2, 1, 3, 1, 1, 3, 2, 2, 9, 1, 7, 3
]

private def checkCase (i : ℕ) : Bool :=
  let n := 2 * i + 1
  if n == 1 || n == 3 || n == 17 || n == 137 || n == 227 then true
  else
    let k := ks.getD i 0
    decide (1 ≤ k) && decide (2 * k * k < n) && isPrime300 (n - 2 * k * k)

private def checkPow2 : ℕ → ℕ → Bool
  | 0, lo => decide (150 ≤ lo) || checkCase lo
  | d + 1, lo => checkPow2 d lo && checkPow2 d (lo + 2 ^ d)

private lemma checkPow2_spec :
    ∀ d lo i, checkPow2 d lo = true → lo ≤ i → i < lo + 2 ^ d → i < 150 → checkCase i = true
  | 0, lo, i, h, hlo, hhi, h150 => by
    have hi : i = lo := by omega
    subst hi
    simp only [checkPow2, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.resolve_left (by omega)
  | d + 1, lo, i, h, hlo, hhi, h150 => by
    simp only [checkPow2, Bool.and_eq_true] at h
    by_cases hmid : i < lo + 2 ^ d
    · exact checkPow2_spec d lo i h.1 hlo hmid h150
    · exact checkPow2_spec d (lo + 2 ^ d) i h.2 (by omega) (by omega) h150

private lemma all_ok : checkPow2 8 0 = true := by decide +kernel

theorem main : OMA.R_oeis_a060003_R1_H1_R1.H1 := by
  intro n hle ⟨hodd, hnotrep⟩
  rcases hodd with ⟨i, rfl⟩
  have hi150 : i < 150 := by omega
  by_cases hex :
      2 * i + 1 = 1 ∨ 2 * i + 1 = 3 ∨ 2 * i + 1 = 17 ∨ 2 * i + 1 = 137 ∨ 2 * i + 1 = 227
  · rcases hex with h | h | h | h | h <;> simp [h]
  · exfalso
    apply hnotrep
    have hchk : checkCase i = true :=
      checkPow2_spec 8 0 i all_ok (Nat.zero_le i) (by omega) hi150
    have hcond :
        ((2 * i + 1 == 1) || (2 * i + 1 == 3) || (2 * i + 1 == 17) ||
          (2 * i + 1 == 137) || (2 * i + 1 == 227)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      omega
    simp only [checkCase, hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at hchk
    obtain ⟨⟨hk1, hklt⟩, hprime⟩ := hchk
    let k := ks.getD i 0
    refine ⟨2 * i + 1 - 2 * k * k, k, isPrime300_spec _ hprime, hk1, ?_⟩
    have hlt : 2 * k * k < 2 * i + 1 := hklt
    have hmul : 2 * k ^ 2 = 2 * k * k := by ring
    omega

end OMA.P_oeis_a060003_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a060003_R1_H1_R1.H1 :=
  OMA.P_oeis_a060003_R1_H1_R1_H1.main
