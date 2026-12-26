import OMAReductions.R_oeis_a087717_R5_H2_R1

/-!
Proof of `oeis-a087717.R5.H2.R1.H1`: the only primes `p ≤ 300` with `p % 4 = 3` such that
`2 * p - 1` and `4 * p - 3` are prime are `p = 19` (already 19 in 0 steps) and
`p = 79` (reaches 3 in 8 steps: `79 → 157 → 313 → 625 → 125 → 25 → 5 → 9 → 3`).
-/

namespace A087717H2

open OMA.S_oeis_a087717

private def noDivOdd (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d = 0 then false
    else noDivOdd n (d + 2) fuel

private def isPrimeSmall (n : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else noDivOdd n 3 20

private lemma noDivOdd_complete {n d fuel : ℕ} (hn : n.Prime) (hd : 3 ≤ d) (hdodd : d % 2 = 1) :
    noDivOdd n d fuel = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold noDivOdd
    split_ifs with hgt hmod
    · rfl
    · exfalso
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hn.eq_one_or_self_of_dvd d hdvd with h1 | rfl
      · omega
      · nlinarith
    · exact ih (by omega) (by omega)

private lemma isPrimeSmall_of_prime {n : ℕ} (hp : n.Prime) : isPrimeSmall n = true := by
  unfold isPrimeSmall
  split_ifs with hlt h2 hev
  · have := hp.two_le; omega
  · rfl
  · exfalso
    have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero hev
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  · exact noDivOdd_complete hp (by omega) (by omega)

private def checkOne (n : ℕ) : Bool :=
  !(isPrimeSmall n && isPrimeSmall (2 * n - 1) && isPrimeSmall (4 * n - 3) &&
      decide (n % 4 = 3)) || decide (n = 19 ∨ n = 79)

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => checkOne lo
  | d + 1 => checkRange lo d && checkRange (lo + 2 ^ d) d

private lemma checkRange_sound {lo d : ℕ} (h : checkRange lo d = true) :
    ∀ p, lo ≤ p → p < lo + 2 ^ d → checkOne p = true := by
  induction d generalizing lo with
  | zero =>
    intro p h1 h2
    have hp : p = lo := by omega
    subst hp
    exact h
  | succ d ih =>
    intro p h1 h2
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hlt : p < lo + 2 ^ d
    · exact ih h.1 p h1 hlt
    · exact ih h.2 p (by omega) (by rw [pow_succ] at h2; omega)

private lemma c0 : checkRange 0 7 = true := by decide
private lemma c1 : checkRange 128 7 = true := by decide
private lemma c2 : checkRange 256 6 = true := by decide

private lemma checkOnly19_79_sound (p : ℕ) (hle : p ≤ 300)
    (h1 : isPrimeSmall p = true) (h2 : isPrimeSmall (2 * p - 1) = true)
    (h3 : isPrimeSmall (4 * p - 3) = true) (h4 : p % 4 = 3) : p = 19 ∨ p = 79 := by
  have hchk : checkOne p = true := by
    by_cases ha : p < 128
    · exact checkRange_sound c0 p (by omega) (by omega)
    · by_cases hb : p < 256
      · exact checkRange_sound c1 p (by omega) (by omega)
      · exact checkRange_sound c2 p (by omega) (by omega)
  unfold checkOne at hchk
  simp only [h1, h2, h3, h4, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at hchk
  exact hchk

private lemma minFac_eq_of_small {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (hd : p ∣ n)
    (hsmall : ∀ d, 2 ≤ d → d < p → ¬ d ∣ n) : n.minFac = p := by
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd hp.two_le hd
  · by_contra hlt
    exact hsmall n.minFac (Nat.minFac_prime (by omega)).two_le (by omega) (Nat.minFac_dvd n)

private lemma step_79 : step 79 = 157 := by
  simp only [step, show (79 : ℕ) = 1 ∨ Nat.Prime 79 from Or.inr (by norm_num), ↓reduceIte]
private lemma step_157 : step 157 = 313 := by
  simp only [step, show (157 : ℕ) = 1 ∨ Nat.Prime 157 from Or.inr (by norm_num), ↓reduceIte]
private lemma step_313 : step 313 = 625 := by
  simp only [step, show (313 : ℕ) = 1 ∨ Nat.Prime 313 from Or.inr (by norm_num), ↓reduceIte]
private lemma step_625 : step 625 = 125 := by
  have hnp : ¬ ((625 : ℕ) = 1 ∨ Nat.Prime 625) := by
    rintro (h | h); · omega
    · exact absurd (h.eq_one_or_self_of_dvd 5 (by norm_num)) (by omega)
  have hmf : Nat.minFac 625 = 5 :=
    minFac_eq_of_small (by omega) (by norm_num) (by norm_num) (by intro d h1 h2; interval_cases d <;> norm_num)
  simp only [step, hnp, ↓reduceIte, hmf]
private lemma step_125 : step 125 = 25 := by
  have hnp : ¬ ((125 : ℕ) = 1 ∨ Nat.Prime 125) := by
    rintro (h | h); · omega
    · exact absurd (h.eq_one_or_self_of_dvd 5 (by norm_num)) (by omega)
  have hmf : Nat.minFac 125 = 5 :=
    minFac_eq_of_small (by omega) (by norm_num) (by norm_num) (by intro d h1 h2; interval_cases d <;> norm_num)
  simp only [step, hnp, ↓reduceIte, hmf]
private lemma step_25 : step 25 = 5 := by
  have hnp : ¬ ((25 : ℕ) = 1 ∨ Nat.Prime 25) := by
    rintro (h | h); · omega
    · exact absurd (h.eq_one_or_self_of_dvd 5 (by norm_num)) (by omega)
  have hmf : Nat.minFac 25 = 5 :=
    minFac_eq_of_small (by omega) (by norm_num) (by norm_num) (by intro d h1 h2; interval_cases d <;> norm_num)
  simp only [step, hnp, ↓reduceIte, hmf]
private lemma step_5 : step 5 = 9 := by
  simp only [step, show (5 : ℕ) = 1 ∨ Nat.Prime 5 from Or.inr (by norm_num), ↓reduceIte]
private lemma step_9 : step 9 = 3 := by
  have hnp : ¬ ((9 : ℕ) = 1 ∨ Nat.Prime 9) := by
    rintro (h | h); · omega
    · exact absurd (h.eq_one_or_self_of_dvd 3 (by norm_num)) (by omega)
  have hmf : Nat.minFac 9 = 3 :=
    minFac_eq_of_small (by omega) (by norm_num) (by norm_num) (by intro d h1 h2; interval_cases d; norm_num)
  simp only [step, hnp, ↓reduceIte, hmf]

private lemma reach_79 : step^[8] 79 = 3 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
    step_79, step_157, step_313, step_625, step_125, step_25, step_5, step_9]

end A087717H2

theorem OMA.solution : OMA.R_oeis_a087717_R5_H2_R1.H1 := by
  intro p hle hp h2p h4p hmod _ _
  have hor := A087717H2.checkOnly19_79_sound p hle
    (A087717H2.isPrimeSmall_of_prime hp)
    (A087717H2.isPrimeSmall_of_prime h2p)
    (A087717H2.isPrimeSmall_of_prime h4p) hmod
  rcases hor with rfl | rfl
  · exact ⟨0, Or.inr rfl⟩
  · exact ⟨8, Or.inl A087717H2.reach_79⟩
