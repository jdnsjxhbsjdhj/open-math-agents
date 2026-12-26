import OMAStatements.S_oeis_a351341

-- Reduction oeis-a351341.R1 of A351341 (three conjectures of Zhi-Wei Sun, Feb 2022).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here, with no gaps:
-- (a) Conjecture 3 for every even k > 3. For even k at least 4, every k-th power is 0 or 1
--     (mod 8), so x^k + y^k - z^k - w^k lies in {-2, ..., 2} (mod 8) and is never 3 (mod 8).
-- (b) Conjecture 2 for k = 4, for every integer n (negative n included), by four explicit
--     identities, valid for all integers X, T, Y, t:
--     2 X^4 - (X^2 + T)^2 - (X^2 - T - 1)^2 = 2 X^2 - T^2 - (T + 1)^2              (odd n),
--     X^4 + Y^4 - (X^2 - 1)^2 - (Y^2 + 1)^2 = 2 X^2 - 2 Y^2 - 2          (n even, not 2 mod 8),
--     (2t^2 - 1)^4 + 1 - (4t^3 + 2t^2 - 6t)^2 - (4t^4 - 6t^2 - 2t + 4)^2 = 16 t - 14   (2 mod 16),
--     (2t^2 - 1)^4 + (2t^2 + 1)^4 - (4t^4 + 4t^3 - 2)^2
--       - (4t^4 - 4t^3 - 4t^2 - 4t + 2)^2 = 16 t - 6                                (10 mod 16).
-- What is left: H1 (conjecture 1, unchanged), H2 (conjecture 2 for k = 5, 6, 7) and
-- H3 (conjecture 3 for odd k > 3).

namespace OMA.R_oeis_a351341_R1

/-- Conjecture 1 of the entry, unchanged. -/
def H1 : Prop :=
  ∀ k ∈ ({4, 5} : Finset ℕ), ∀ n : ℤ, ∃ x y z w : ℕ,
    n = (x : ℤ) ^ k + (y : ℤ) ^ k - ((z : ℤ) ^ 3 + (w : ℤ) ^ 3)

/-- Conjecture 2 of the entry for k = 5, 6 and 7. -/
def H2 : Prop :=
  ∀ k ∈ ({5, 6, 7} : Finset ℕ), ∀ n : ℤ, ∃ x y z w : ℕ,
    n = (x : ℤ) ^ k + (y : ℤ) ^ k - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2)

/-- Conjecture 3 of the entry for odd k. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 < k → k % 2 = 1 → ∀ x y z w : ℕ, x ^ k + y ^ k ≠ z ^ k + w ^ k + 3

/-- An even power with exponent at least 4 is 0 or 1 modulo 8. -/
theorem pow_even_mod_eight (x m : ℕ) (hm : 2 ≤ m) :
    x ^ (2 * m) % 8 = 0 ∨ x ^ (2 * m) % 8 = 1 := by
  rcases Nat.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · left
    have hd : 8 ∣ (a + a) ^ (2 * m) := by
      rw [← two_mul, mul_pow]
      exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega : 3 ≤ 2 * m)) _
    exact Nat.mod_eq_zero_of_dvd hd
  · right
    obtain ⟨c, hc⟩ := Nat.even_mul_succ_self a
    have h2 : (2 * a + 1) ^ 2 = 8 * c + 1 := by
      have : (2 * a + 1) ^ 2 = 4 * (a * (a + 1)) + 1 := by ring
      rw [this, hc]; ring
    rw [pow_mul, h2, Nat.pow_mod]
    have : (8 * c + 1) % 8 = 1 := by omega
    rw [this, one_pow]
    rfl

/-- Conjecture 3 for even k > 3, by reduction modulo 8. -/
theorem even_case (k : ℕ) (hk : 3 < k) (he : k % 2 = 0) (x y z w : ℕ) :
    x ^ k + y ^ k ≠ z ^ k + w ^ k + 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
  have hm : 2 ≤ m := by omega
  have hx := pow_even_mod_eight x m hm
  have hy := pow_even_mod_eight y m hm
  have hz := pow_even_mod_eight z m hm
  have hw := pow_even_mod_eight w m hm
  intro h
  omega

/-- First identity: 2 X^4 - (X^2 + T)^2 - (X^2 - T - 1)^2 = 2 X^2 - T^2 - (T + 1)^2. -/
theorem key_odd (X T : ℤ) : ∃ x y z w : ℕ,
    2 * X ^ 2 - T ^ 2 - (T + 1) ^ 2 = (x : ℤ) ^ 4 + (y : ℤ) ^ 4 - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2) := by
  refine ⟨X.natAbs, X.natAbs, (X ^ 2 + T).natAbs, (X ^ 2 - T - 1).natAbs, ?_⟩
  simp only [Int.natCast_natAbs, sq_abs, Even.pow_abs (by decide : Even 4)]
  ring

/-- Second identity: X^4 + Y^4 - (X^2 - 1)^2 - (Y^2 + 1)^2 = 2 X^2 - 2 Y^2 - 2. -/
theorem key_even (X Y : ℤ) : ∃ x y z w : ℕ,
    2 * X ^ 2 - 2 * Y ^ 2 - 2 = (x : ℤ) ^ 4 + (y : ℤ) ^ 4 - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2) := by
  refine ⟨X.natAbs, Y.natAbs, (X ^ 2 - 1).natAbs, (Y ^ 2 + 1).natAbs, ?_⟩
  simp only [Int.natCast_natAbs, sq_abs, Even.pow_abs (by decide : Even 4)]
  ring

/-- Conjecture 2 for k = 4 and every integer n that is not 2 (mod 8). -/
theorem four_case (n : ℤ) (hn : n % 8 ≠ 2) : ∃ x y z w : ℕ,
    n = (x : ℤ) ^ 4 + (y : ℤ) ^ 4 - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2) := by
  rcases Int.emod_two_eq_zero_or_one n with h0 | h1
  · obtain ⟨N, hN⟩ : ∃ N : ℤ, n = 2 * N - 2 := ⟨n / 2 + 1, by omega⟩
    rcases Int.emod_two_eq_zero_or_one N with hN0 | hN1
    · obtain ⟨q, hq⟩ : ∃ q : ℤ, N = 4 * q := ⟨N / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := key_even (q + 1) (q - 1)
      exact ⟨x, y, z, w, by rw [← h, hN, hq]; ring⟩
    · obtain ⟨X, hX⟩ : ∃ X : ℤ, N = 2 * X - 1 := ⟨(N + 1) / 2, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := key_even X (X - 1)
      exact ⟨x, y, z, w, by rw [← h, hN, hX]; ring⟩
  · obtain ⟨M, hM⟩ : ∃ M : ℤ, n = 2 * M - 1 := ⟨(n + 1) / 2, by omega⟩
    by_cases hM1 : 1 ≤ M
    · obtain ⟨x, y, z, w, h⟩ := key_odd M (M - 1)
      exact ⟨x, y, z, w, by rw [← h, hM]; ring⟩
    · obtain ⟨x, y, z, w, h⟩ := key_odd (-M) (-M)
      exact ⟨x, y, z, w, by rw [← h, hM]; ring⟩

/-- Third identity: (2t^2-1)^4 + 1^4 - (4t^3+2t^2-6t)^2 - (4t^4-6t^2-2t+4)^2 = 16 t - 14. -/
theorem key_2_mod_16 (t : ℤ) : ∃ x y z w : ℕ,
    16 * t - 14 = (x : ℤ) ^ 4 + (y : ℤ) ^ 4 - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2) := by
  refine ⟨(2 * t ^ 2 - 1).natAbs, 1, (4 * t ^ 3 + 2 * t ^ 2 - 6 * t).natAbs,
    (4 * t ^ 4 - 6 * t ^ 2 - 2 * t + 4).natAbs, ?_⟩
  simp only [Int.natCast_natAbs, sq_abs, Even.pow_abs (by decide : Even 4)]
  push_cast
  ring

/-- Fourth identity:
(2t^2-1)^4 + (2t^2+1)^4 - (4t^4+4t^3-2)^2 - (4t^4-4t^3-4t^2-4t+2)^2 = 16 t - 6. -/
theorem key_10_mod_16 (t : ℤ) : ∃ x y z w : ℕ,
    16 * t - 6 = (x : ℤ) ^ 4 + (y : ℤ) ^ 4 - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2) := by
  refine ⟨(2 * t ^ 2 - 1).natAbs, (2 * t ^ 2 + 1).natAbs, (4 * t ^ 4 + 4 * t ^ 3 - 2).natAbs,
    (4 * t ^ 4 - 4 * t ^ 3 - 4 * t ^ 2 - 4 * t + 2).natAbs, ?_⟩
  simp only [Int.natCast_natAbs, sq_abs, Even.pow_abs (by decide : Even 4)]
  ring

/-- Conjecture 2 for k = 4 and every integer n = 2 (mod 8). -/
theorem four_case_two_mod_eight (n : ℤ) (hn : n % 8 = 2) : ∃ x y z w : ℕ,
    n = (x : ℤ) ^ 4 + (y : ℤ) ^ 4 - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2) := by
  by_cases h16 : n % 16 = 2
  · obtain ⟨x, y, z, w, h⟩ := key_2_mod_16 ((n + 14) / 16)
    exact ⟨x, y, z, w, by rw [← h]; omega⟩
  · obtain ⟨x, y, z, w, h⟩ := key_10_mod_16 ((n + 6) / 16)
    exact ⟨x, y, z, w, by rw [← h]; omega⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a351341.main := by
  intro h1 h2 h3
  refine ⟨h1, ?_, ?_⟩
  · intro k hk n
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | hk
    · by_cases h8 : n % 8 = 2
      · exact four_case_two_mod_eight n h8
      · exact four_case n h8
    · exact h2 k (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hk) n
  · intro k hk x y z w
    rcases Nat.mod_two_eq_zero_or_one k with he | ho
    · exact even_case k hk he x y z w
    · exact h3 k hk ho x y z w

end OMA.R_oeis_a351341_R1
