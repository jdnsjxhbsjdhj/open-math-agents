import OMAReductions.R_oeis_a084745_R1_H2_R1
import Mathlib

private lemma two_mul_add_two_lt_pow {n : ℕ} (hn : 21 < n) : ∀ k : ℕ, 1 ≤ k → 2 * k + 2 < n ^ k
  | 0, hk => by omega
  | 1, _ => by simp; omega
  | k + 2, _ => by
    have ih := two_mul_add_two_lt_pow hn (k + 1) (by omega)
    rw [pow_succ]
    nlinarith

private lemma pow_mod_two (n : ℕ) : ∀ k : ℕ, 1 ≤ k → (n ^ k) % 2 = n % 2
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := pow_mod_two n (k + 1) (by omega)
    rw [pow_succ, Nat.mul_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp [h0]
    · simp [h1]

theorem OMA.solution : OMA.R_oeis_a084745_R1_H2_R1.H1 := by
  intro n hn hp1 hp2 hp3 hp4
  constructor
  · rintro ⟨k, hk1, hp⟩
    have hk5 : 5 ≤ k := by
      by_contra hlt
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl
      · exact hp1 (by simpa using hp)
      · exact hp2 hp
      · exact hp3 hp
      · exact hp4 hp
    have hgt : 2 * k + 2 < n ^ k := two_mul_add_two_lt_pow hn k hk1
    have hlt_diff : k < n ^ k - k := by omega
    have hodd_diff : Odd (n ^ k - k) := hp.odd_of_ne_two (by omega)
    have hodd_nk : Odd (n + k) := by
      rw [Nat.odd_iff] at hodd_diff ⊢
      have heq : (n ^ k - k) + k = n ^ k := by omega
      have hmod := congrArg (· % 2) heq
      rw [pow_mod_two n k hk1] at hmod
      omega
    have hcop : n.Coprime k := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hle : n.gcd k ≤ k := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n k)
      have hdvd : n.gcd k ∣ n ^ k - k := by
        obtain ⟨a, ha⟩ := Nat.gcd_dvd_right n k
        obtain ⟨b, hb⟩ := (Nat.gcd_dvd_left n k).trans (dvd_pow_self n (by omega : k ≠ 0))
        refine ⟨b - a, ?_⟩
        rw [Nat.mul_sub_left_distrib, ← hb, ← ha]
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hself
      · exact h1
      · omega
    exact ⟨k, hk5, hodd_nk, hcop, hp⟩
  · rintro ⟨k, hk5, _, _, hp⟩
    exact ⟨k, by omega, hp⟩
