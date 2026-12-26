import OMAReductions.R_oeis_a087717_R5_H1_R1

/-!
Proof of `oeis-a087717.R5.H1.R1.H1`: there is no prime `p ≤ 300` with `p % 4 = 1`
such that `2 * p - 1` and `4 * p - 3` are also prime.
-/

namespace A087717H1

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
  !(isPrimeSmall n && isPrimeSmall (2 * n - 1) && isPrimeSmall (4 * n - 3) && decide (n % 4 = 1))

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

end A087717H1

theorem OMA.solution : OMA.R_oeis_a087717_R5_H1_R1.H1 := by
  intro p hle hp h2p h4p hmod
  exfalso
  have hchk : A087717H1.checkOne p = true := by
    by_cases h1 : p < 128
    · exact A087717H1.checkRange_sound A087717H1.c0 p (by omega) (by omega)
    · by_cases h2 : p < 256
      · exact A087717H1.checkRange_sound A087717H1.c1 p (by omega) (by omega)
      · exact A087717H1.checkRange_sound A087717H1.c2 p (by omega) (by omega)
  unfold A087717H1.checkOne at hchk
  have ht : (A087717H1.isPrimeSmall p && A087717H1.isPrimeSmall (2 * p - 1) &&
      A087717H1.isPrimeSmall (4 * p - 3) && decide (p % 4 = 1)) = true := by
    simp [A087717H1.isPrimeSmall_of_prime hp, A087717H1.isPrimeSmall_of_prime h2p,
      A087717H1.isPrimeSmall_of_prime h4p, hmod]
  rw [ht] at hchk
  exact Bool.noConfusion hchk
