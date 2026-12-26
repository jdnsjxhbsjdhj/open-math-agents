import OMAReductions.R_mse_5135958_R1

/-!
For the branch where 5 divides k, certify all indices through 300.
Above that bound, sieve the open interval by the wheel modulo 5 and 7
and by the remaining primes up to 6k. The center 6k² is always zero
modulo 5. Modulo 7 it is zero in H1 and nonzero in H2.

Source: https://math.stackexchange.com/questions/5135958
Parent: https://github.com/lefttosolve2/open-math-agents/pull/265825
-/

namespace OMA.R_mse_5135958_R1_H1_R1

open OMA.S_mse_5135958

-- The two factors are strictly below the next square. For either
-- composite factor, its least prime divisor would survive the size cut.
private theorem sieve {k n : ℕ} (hn : 1 ≤ n) (hu : n < 6 * k ^ 2 + 2 * k)
    (h5 : n % 5 ≠ 1 ∧ n % 5 ≠ 4) (h7 : n % 7 ≠ 1 ∧ n % 7 ≠ 6)
    (hs : ∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ 6 * k → ¬ p ∣ (6 * n - 1) * (6 * n + 1)) :
    InT n := by
  have avoid : ∀ p : ℕ, p.Prime → p ≤ 6 * k → ¬ p ∣ (6 * n - 1) * (6 * n + 1) := by
    intro p hp hpk
    by_cases h : 11 ≤ p
    · exact hs p hp h hpk
    intro hd
    have low := hp.two_le
    have high : p ≤ 10 := by omega
    rcases hp.dvd_mul.mp hd with hd | hd <;>
      interval_cases p <;> norm_num at hp <;> omega
  have upper : 6 * n + 1 < (6 * k + 1) ^ 2 := by nlinarith
  have test : ∀ m : ℕ, 2 ≤ m → m ≤ 6 * n + 1 → m ∣ (6 * n - 1) * (6 * n + 1) →
      m.Prime := by
    intro m hm hm' hd
    by_contra hc
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hc
    have hcut : m.minFac ≤ 6 * k := by
      by_contra! h
      have hle := Nat.pow_le_pow_left (show 6 * k + 1 ≤ m.minFac by omega) 2
      omega
    exact avoid _ (Nat.minFac_prime (by omega : m ≠ 1)) hcut (dvd_trans (Nat.minFac_dvd m) hd)
  exact ⟨hn, test _ (by omega) (by omega) (dvd_mul_right _ _),
    test _ (by omega) le_rfl (dvd_mul_left _ _)⟩

-- For each multiple of five, either the input pair is not prime
-- or the displayed index witnesses both strict inequalities.
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem initial (i : Fin 61) :
    let k := 5 * i.val
    2 ≤ k → (6 * k - 1).Prime → (6 * k + 1).Prime →
      ∃ n : ℕ, InT n ∧ 6 * k ^ 2 - 2 * k < n ∧ n < 6 * k ^ 2 + 2 * k := by
  dsimp only
  fin_cases i
  · norm_num
  · intro _ _ _
    exact ⟨143, by norm_num [InT]⟩
  · intro _ _ _
    exact ⟨588, by norm_num [InT]⟩
  · norm_num
  · norm_num
  · intro _ _ _
    exact ⟨3712, by norm_num [InT]⟩
  · intro _ _ _
    exact ⟨5343, by norm_num [InT]⟩
  · norm_num
  · intro _ _ _
    exact ⟨9532, by norm_num [InT]⟩
  · intro _ _ _
    exact ⟨12078, by norm_num [InT]⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro _ _ _
    exact ⟨29272, by norm_num [InT]⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro _ _ _
    exact ⟨53967, by norm_num [InT]⟩
  · intro _ _ _
    exact ⟨59810, by norm_num [InT]⟩
  · norm_num
  · intro _ _ _
    exact ⟨72398, by norm_num [InT]⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro _ _ _
    exact ⟨109088, by norm_num [InT]⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro _ _ _
    exact ⟨173100, by norm_num [InT]⟩
  · intro _ _ _
    exact ⟨183407, by norm_num [InT]⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro _ _ _
    exact ⟨251780, by norm_num [InT]⟩
  · norm_num
  · intro _ _ _
    exact ⟨276972, by norm_num [InT]⟩
  · intro _ _ _
    exact ⟨289978, by norm_num [InT]⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro _ _ _
    exact ⟨436895, by norm_num [InT]⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k % 5 = 0 → k % 7 = 0 → (6 * k - 1).Prime → (6 * k + 1).Prime →
    ∃ n : ℕ, 6 * k ^ 2 - 2 * k < n ∧ n < 6 * k ^ 2 + 2 * k ∧
      (n % 5 ≠ 1 ∧ n % 5 ≠ 4) ∧ (n % 7 ≠ 1 ∧ n % 7 ≠ 6) ∧
      ∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ 6 * k → ¬ p ∣ (6 * n - 1) * (6 * n + 1)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k % 5 = 0 → k % 7 ≠ 0 → (6 * k - 1).Prime → (6 * k + 1).Prime →
    ∃ n : ℕ, 6 * k ^ 2 - 2 * k < n ∧ n < 6 * k ^ 2 + 2 * k ∧
      (n % 5 ≠ 1 ∧ n % 5 ≠ 4) ∧ (n % 7 ≠ 1 ∧ n % 7 ≠ 6) ∧
      ∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ 6 * k → ¬ p ∣ (6 * n - 1) * (6 * n + 1)

theorem main : H1 → H2 → OMA.R_mse_5135958_R1.H1 := by
  intro h1 h2 k hk hk5 hp hq
  by_cases hb : k ≤ 300
  · let i : Fin 61 := ⟨k / 5, by omega⟩
    have he : 5 * i.val = k := by dsimp [i]; omega
    have hi := initial i
    dsimp only at hi
    rw [he] at hi
    exact hi hk hp hq
  have hw : ∃ n : ℕ, 6 * k ^ 2 - 2 * k < n ∧ n < 6 * k ^ 2 + 2 * k ∧
      (n % 5 ≠ 1 ∧ n % 5 ≠ 4) ∧ (n % 7 ≠ 1 ∧ n % 7 ≠ 6) ∧
      ∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ 6 * k → ¬ p ∣ (6 * n - 1) * (6 * n + 1) := by
    by_cases h : k % 7 = 0
    · exact h1 k (by omega) hk5 h hp hq
    · exact h2 k (by omega) hk5 h hp hq
  obtain ⟨n, hl, hu, h5, h7, hs⟩ := hw
  exact ⟨n, sieve (by omega) hu h5 h7 hs, hl, hu⟩

end OMA.R_mse_5135958_R1_H1_R1
