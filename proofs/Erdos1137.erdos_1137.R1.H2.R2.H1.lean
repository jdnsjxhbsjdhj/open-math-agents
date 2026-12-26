import OMAReductions.R_Erdos1137_erdos_1137_R1_H2_R2

-- Step Erdos1137.erdos_1137.R1.H2.R2.H1: arbitrarily large prime gaps. If every gap were < B, take
-- m = (B+1)! and i + 1 = count of primes below m + 2. Then nth i < m + 2 <= nth (i+1) < m + 2 + B,
-- so nth (i+1) = m + k with 2 <= k <= B + 1. But k divides m, hence divides the prime m + k,
-- which is impossible.

theorem OMA.solution : OMA.R_Erdos1137_erdos_1137_R1_H2_R2.H1 := by
  intro B
  by_contra hcon
  push_neg at hcon
  have hm1 : 1 ≤ (B + 1).factorial := Nat.factorial_pos _
  have h3 : Nat.count Nat.Prime 3 = 1 := by decide
  have hc : 1 ≤ Nat.count Nat.Prime ((B + 1).factorial + 2) := by
    have := Nat.count_monotone Nat.Prime (show 3 ≤ (B + 1).factorial + 2 by omega)
    omega
  obtain ⟨i, hi⟩ : ∃ i, i + 1 = Nat.count Nat.Prime ((B + 1).factorial + 2) :=
    ⟨_, Nat.sub_add_cancel hc⟩
  have h1 : Nat.nth Nat.Prime i < (B + 1).factorial + 2 := Nat.nth_lt_of_lt_count (by omega)
  have h2 : (B + 1).factorial + 2 ≤ Nat.nth Nat.Prime (i + 1) := by
    rw [hi]
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes ((B + 1).factorial + 2)
    exact Nat.le_nth_count' ⟨p, hp2, hp1⟩
  have hg := hcon i
  unfold primeGap at hg
  have hq := Nat.prime_nth_prime (i + 1)
  set q := Nat.nth Nat.Prime (i + 1) with hqdef
  set m := (B + 1).factorial with hmdef
  have hk1 : 2 ≤ q - m := by omega
  have hk2 : q - m ≤ B + 1 := by omega
  have hdm : q - m ∣ m := Nat.dvd_factorial (by omega) hk2
  have hdq : q - m ∣ m + (q - m) := Nat.dvd_add hdm (dvd_refl _)
  have e : m + (q - m) = q := by omega
  rw [e] at hdq
  rcases hq.eq_one_or_self_of_dvd _ hdq with h | h <;> omega
