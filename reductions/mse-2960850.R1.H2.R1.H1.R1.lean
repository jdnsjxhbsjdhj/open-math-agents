import OMAReductions.R_mse_2960850_R1_H2_R1

-- Reduction mse-2960850.R1.H2.R1.H1.R1 of step mse-2960850.R1.H2.R1.H1
-- Credit: @justinehler

/-!
# Reduction `mse-2960850.R1.H2.R1.H1.R1`: Eliminating `ω(m) = 2` and splitting `F = 5` at `k = 1` vs `k ≥ 5`

Target: `OMA.R_mse_2960850_R1_H2_R1.H1` — no odd perfect number `N = 5 ^ k * m ^ 2` has `5` as its
special prime (`k % 4 = 1`, `Odd m`, `0 < m`, `¬ 5 ∣ m`, `3 ∣ m`, `2 ≤ m.primeFactors.card`,
`8 * m ^ 2 < 5 * σ(m ^ 2)`).

In this reduction we prove unconditionally:
1. **Geometric-sum divisibility**: if `r ∣ n`, then `(∑ i ∈ range r, p ^ i) ∣ ∑ i ∈ range n, p ^ i`.
2. **Elimination of `ω(m) = 2`** (so `3 ≤ m.primeFactors.card`):
   If `m.primeFactors = {3, p}`, then the abundancy bound `8 * m ^ 2 < 5 * σ(m ^ 2)` together with
   the Euler-product upper bound `2 * (p - 1) * σ(m ^ 2) < 3 * p * m ^ 2` forces `p < 16`, so
   `p ∈ {7, 11, 13}` (since `p` is odd, `p ≠ 3`, and `p ≠ 5`). Writing `m = 3 ^ a * p ^ b` with
   `b ≥ 1`, `σ(p ^ (2 * b))` divides `2 * 5 ^ k * 3 ^ (2 * a) * p ^ (2 * b)` and is odd and
   coprime to `p`. In each case we derive a contradiction:
   * `p = 7`: `5 ∤ σ(7 ^ (2 * b))` (since `7 ^ (2 * b + 1) % 5 ∈ {2, 3}`); if `3 ∣ 2 * b + 1` then
     `19 ∣ 57 = σ(7 ^ 2) ∣ σ(7 ^ (2 * b))`, impossible; if `3 ∤ 2 * b + 1` then `3 ∤ σ(7 ^ (2 * b))`,
     forcing `σ(7 ^ (2 * b)) = 1`, contradicting `b ≥ 1`.
   * `p = 13`: identical, with `13 ^ (2 * b + 1) % 5 ∈ {2, 3}` and `61 ∣ 183 = σ(13 ^ 2)`.
   * `p = 11`: `3 ∤ σ(11 ^ (2 * b))` (since `11 ^ (2 * b + 1) % 3 = 2`); if `5 ∣ 2 * b + 1` then
     `3221 ∣ 16105 = σ(11 ^ 4) ∣ σ(11 ^ (2 * b))`, impossible; if `5 ∤ 2 * b + 1` then
     `5 ∤ σ(11 ^ (2 * b))`, forcing `σ(11 ^ (2 * b)) = 1`, contradicting `b ≥ 1`.
3. **Sharp split at `k = 1` vs `k ≥ 5`**:
   * `H1` (`k = 1`): `σ(5) = 6` simplifies the equation to `3 * σ(m ^ 2) ≠ 5 * m ^ 2`, with
     `3 ≤ m.primeFactors.card`.
   * `H2` (`k ≥ 5`): monotonicity of `σ(5 ^ k) / 5 ^ k` yields the sharp upper bound
     `1953 * σ(m ^ 2) ≤ 3125 * m ^ 2` (so `σ(m ^ 2) / m ^ 2 ∈ (8/5, 3125/1953]`, a window of width
     less than `0.000103`), alongside `3 ≤ m.primeFactors.card`.
-/

namespace OMA.R_mse_2960850_R1_H2_R1_H1_R1

open scoped BigOperators

-- ============================================================================
-- Section 1: Basic σ(p^a) and geometric-sum helpers
-- ============================================================================

private lemma sigma_prime_pow_sum {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ a) = ∑ i ∈ Finset.range (a + 1), p ^ i := by
  rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp

private lemma sigma_prime_pow_geom {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * ArithmeticFunction.sigma 1 (p ^ a) + 1 = p ^ (a + 1) := by
  rw [sigma_prime_pow_sum hp a]
  have hp1 : 1 ≤ p := hp.one_le
  induction a with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one]
    omega
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
    have hstep : p ^ (a + 1) + (p - 1) * p ^ (a + 1) = p * p ^ (a + 1) := by
      have : 1 + (p - 1) = p := by omega
      calc p ^ (a + 1) + (p - 1) * p ^ (a + 1)
          = (1 + (p - 1)) * p ^ (a + 1) := by ring
        _ = p * p ^ (a + 1) := by rw [this]
    rw [hstep, ← pow_succ']

private lemma sigma_prime_pow_lt {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * ArithmeticFunction.sigma 1 (p ^ a) < p * p ^ a := by
  have h := sigma_prime_pow_geom hp a
  rw [pow_succ'] at h
  omega

private lemma sigma_prime_pow_pos {p : ℕ} (hp : p.Prime) (a : ℕ) :
    0 < ArithmeticFunction.sigma 1 (p ^ a) := by
  rw [sigma_prime_pow_sum hp a]
  have h0 : 0 ∈ Finset.range (a + 1) := Finset.mem_range.mpr (Nat.succ_pos a)
  have hle : p ^ 0 ≤ ∑ i ∈ Finset.range (a + 1), p ^ i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa using hle)

private lemma geom_sum_mul (p r t : ℕ) :
    (∑ i ∈ Finset.range r, p ^ i) * (∑ j ∈ Finset.range t, p ^ (r * j)) =
      ∑ i ∈ Finset.range (r * t), p ^ i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_succ, Finset.sum_range_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_add, Nat.add_comm]

private lemma geom_sum_dvd_mul {p r n : ℕ} (h : r ∣ n) :
    (∑ i ∈ Finset.range r, p ^ i) ∣ ∑ i ∈ Finset.range n, p ^ i := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨∑ j ∈ Finset.range t, p ^ (r * j), (geom_sum_mul p r t).symm⟩

private lemma sigma_prime_pow_mod_of_dvd_sub {p q a : ℕ} (hp : p.Prime) (hq : q ∣ p - 1) :
    ArithmeticFunction.sigma 1 (p ^ a) % q = (a + 1) % q := by
  rw [sigma_prime_pow_sum hp a]
  have hp_mod : p % q = 1 % q := by
    obtain ⟨c, hc⟩ := hq
    have hp1 : p = q * c + 1 := by have := hp.one_le; omega
    rw [hp1, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hpow : p ^ (a + 1) % q = 1 % q := by
      rw [Nat.pow_mod, hp_mod, ← Nat.pow_mod, one_pow]
    rw [hpow, ← Nat.add_mod]

private lemma sigma_prime_pow_odd_of_odd {p : ℕ} (hp : p.Prime) (hodd : Odd p) (b : ℕ) :
    Odd (ArithmeticFunction.sigma 1 (p ^ (2 * b))) := by
  have h2 : 2 ∣ p - 1 := by obtain ⟨u, rfl⟩ := hodd; exact ⟨u, by omega⟩
  have hmod := sigma_prime_pow_mod_of_dvd_sub (a := 2 * b) hp h2
  rw [Nat.odd_iff, hmod]
  omega

private lemma sigma_prime_pow_coprime {p : ℕ} (hp : p.Prime) (a : ℕ) :
    Nat.Coprime (ArithmeticFunction.sigma 1 (p ^ a)) p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  have h1 : p ∣ (p - 1) * ArithmeticFunction.sigma 1 (p ^ a) := dvd_mul_of_dvd_right hdvd (p - 1)
  have h2 : p ∣ p ^ (a + 1) := dvd_pow_self p (Nat.succ_ne_zero a)
  have hgeom := sigma_prime_pow_geom hp a
  rw [← hgeom] at h2
  have h3 : p ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact hp.not_dvd_one h3

private lemma odd_pow_mod_five_two (b : ℕ) : 2 ^ (2 * b + 1) % 5 = 2 ∨ 2 ^ (2 * b + 1) % 5 = 3 := by
  induction b with
  | zero => left; norm_num
  | succ b ih =>
    have heq : 2 ^ (2 * (b + 1) + 1) = 4 * 2 ^ (2 * b + 1) := by
      have : 2 * (b + 1) + 1 = (2 * b + 1) + 2 := by omega
      rw [this, pow_add]; ring
    rw [heq, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

private lemma odd_pow_mod_five_three (b : ℕ) : 3 ^ (2 * b + 1) % 5 = 2 ∨ 3 ^ (2 * b + 1) % 5 = 3 := by
  induction b with
  | zero => right; norm_num
  | succ b ih =>
    have heq : 3 ^ (2 * (b + 1) + 1) = 9 * 3 ^ (2 * b + 1) := by
      have : 2 * (b + 1) + 1 = (2 * b + 1) + 2 := by omega
      rw [this, pow_add]; ring
    rw [heq, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

private lemma odd_pow_mod_three_two (b : ℕ) : 2 ^ (2 * b + 1) % 3 = 2 := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    have heq : 2 ^ (2 * (b + 1) + 1) = 4 * 2 ^ (2 * b + 1) := by
      have : 2 * (b + 1) + 1 = (2 * b + 1) + 2 := by omega
      rw [this, pow_add]; ring
    rw [heq, Nat.mul_mod, ih]

private lemma not_dvd_of_prime_ne {q p k a b : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hq5 : q ≠ 5) (hqp : q ≠ p) :
    ¬ q ∣ 2 * 5 ^ k * 3 ^ (2 * a) * p ^ (2 * b) := by
  intro hdvd
  rcases hq.dvd_mul.mp hdvd with h1 | hpb
  · rcases hq.dvd_mul.mp h1 with h2 | h3a
    · rcases hq.dvd_mul.mp h2 with h2' | h5k
      · exact hq2 ((Nat.dvd_prime Nat.prime_two).mp h2' |>.resolve_left hq.ne_one)
      · exact hq5 ((Nat.dvd_prime (by norm_num)).mp (hq.dvd_of_dvd_pow h5k) |>.resolve_left hq.ne_one)
    · exact hq3 ((Nat.dvd_prime Nat.prime_three).mp (hq.dvd_of_dvd_pow h3a) |>.resolve_left hq.ne_one)
  · exact hqp ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hpb) |>.resolve_left hq.ne_one)

-- ============================================================================
-- Section 2: Eliminating p ∈ {7, 11, 13} for ω(m) = 2
-- ============================================================================

private lemma eliminate_p_7 {k a b : ℕ} (hb : 1 ≤ b)
    (hdvd : ArithmeticFunction.sigma 1 (7 ^ (2 * b)) ∣ 2 * 5 ^ k * 3 ^ (2 * a) * 7 ^ (2 * b)) :
    False := by
  have hp7 : Nat.Prime 7 := by norm_num
  have hodd_s : Odd (ArithmeticFunction.sigma 1 (7 ^ (2 * b))) :=
    sigma_prime_pow_odd_of_odd hp7 (by decide) b
  have hnot2 : ¬ 2 ∣ ArithmeticFunction.sigma 1 (7 ^ (2 * b)) :=
    fun h => (Nat.not_even_iff_odd.mpr hodd_s) (even_iff_two_dvd.mpr h)
  have hnot5 : ¬ 5 ∣ ArithmeticFunction.sigma 1 (7 ^ (2 * b)) := by
    intro h5
    have hgeom := sigma_prime_pow_geom hp7 (2 * b)
    have hpow5 : 7 ^ (2 * b + 1) % 5 = 2 ^ (2 * b + 1) % 5 := by
      rw [Nat.pow_mod, show 7 % 5 = 2 by norm_num]
    have hs0 : ArithmeticFunction.sigma 1 (7 ^ (2 * b)) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
    have h1 : 7 ^ (2 * b + 1) % 5 = 1 := by
      rw [← hgeom, Nat.add_mod, Nat.mul_mod, hs0]
    rw [hpow5] at h1
    rcases odd_pow_mod_five_two b with h | h <;> omega
  by_cases h3e : 3 ∣ 2 * b + 1
  · have h57 : 57 ∣ ArithmeticFunction.sigma 1 (7 ^ (2 * b)) := by
      rw [sigma_prime_pow_sum hp7 (2 * b)]
      simpa [Finset.sum_range_succ] using (geom_sum_dvd_mul (p := 7) h3e)
    have h19 : 19 ∣ 2 * 5 ^ k * 3 ^ (2 * a) * 7 ^ (2 * b) :=
      ((show 19 ∣ 57 by norm_num).trans h57).trans hdvd
    exact not_dvd_of_prime_ne (by norm_num) hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h19
  · have hnot3 : ¬ 3 ∣ ArithmeticFunction.sigma 1 (7 ^ (2 * b)) := by
      intro h3
      have hmod := sigma_prime_pow_mod_of_dvd_sub (a := 2 * b) hp7 (show 3 ∣ 7 - 1 by norm_num)
      have hs0 : ArithmeticFunction.sigma 1 (7 ^ (2 * b)) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
      rw [hs0] at hmod
      exact h3e (Nat.dvd_of_mod_eq_zero hmod.symm)
    have hcop : Nat.Coprime (ArithmeticFunction.sigma 1 (7 ^ (2 * b)))
        (2 * 5 ^ k * 3 ^ (2 * a) * 7 ^ (2 * b)) := by
      have c2 : Nat.Coprime (ArithmeticFunction.sigma 1 (7 ^ (2 * b))) 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
      have c5 : Nat.Coprime (ArithmeticFunction.sigma 1 (7 ^ (2 * b))) 5 :=
        ((show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr hnot5).symm
      have c3 : Nat.Coprime (ArithmeticFunction.sigma 1 (7 ^ (2 * b))) 3 :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3).symm
      have c7 : Nat.Coprime (ArithmeticFunction.sigma 1 (7 ^ (2 * b))) 7 :=
        sigma_prime_pow_coprime hp7 (2 * b)
      exact ((c2.mul_right (c5.pow_right k)).mul_right (c3.pow_right (2 * a))).mul_right (c7.pow_right (2 * b))
    have h1 : ArithmeticFunction.sigma 1 (7 ^ (2 * b)) = 1 :=
      Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_right (by simpa using hdvd))
    have hge : 8 ≤ ArithmeticFunction.sigma 1 (7 ^ (2 * b)) := by
      rw [sigma_prime_pow_sum hp7 (2 * b)]
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (2 * b + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        exact Finset.mem_range.mpr (by omega)
      have hle := Finset.sum_le_sum_of_subset (f := fun i => 7 ^ i) hsub
      simpa using hle
    omega

private lemma eliminate_p_13 {k a b : ℕ} (hb : 1 ≤ b)
    (hdvd : ArithmeticFunction.sigma 1 (13 ^ (2 * b)) ∣ 2 * 5 ^ k * 3 ^ (2 * a) * 13 ^ (2 * b)) :
    False := by
  have hp13 : Nat.Prime 13 := by norm_num
  have hodd_s : Odd (ArithmeticFunction.sigma 1 (13 ^ (2 * b))) :=
    sigma_prime_pow_odd_of_odd hp13 (by decide) b
  have hnot2 : ¬ 2 ∣ ArithmeticFunction.sigma 1 (13 ^ (2 * b)) :=
    fun h => (Nat.not_even_iff_odd.mpr hodd_s) (even_iff_two_dvd.mpr h)
  have hnot5 : ¬ 5 ∣ ArithmeticFunction.sigma 1 (13 ^ (2 * b)) := by
    intro h5
    have hgeom := sigma_prime_pow_geom hp13 (2 * b)
    have hpow5 : 13 ^ (2 * b + 1) % 5 = 3 ^ (2 * b + 1) % 5 := by
      rw [Nat.pow_mod, show 13 % 5 = 3 by norm_num]
    have hs0 : ArithmeticFunction.sigma 1 (13 ^ (2 * b)) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
    have h1 : 13 ^ (2 * b + 1) % 5 = 1 := by
      rw [← hgeom, Nat.add_mod, Nat.mul_mod, hs0]
    rw [hpow5] at h1
    rcases odd_pow_mod_five_three b with h | h <;> omega
  by_cases h3e : 3 ∣ 2 * b + 1
  · have h183 : 183 ∣ ArithmeticFunction.sigma 1 (13 ^ (2 * b)) := by
      rw [sigma_prime_pow_sum hp13 (2 * b)]
      simpa [Finset.sum_range_succ] using (geom_sum_dvd_mul (p := 13) h3e)
    have h61 : 61 ∣ 2 * 5 ^ k * 3 ^ (2 * a) * 13 ^ (2 * b) :=
      ((show 61 ∣ 183 by norm_num).trans h183).trans hdvd
    exact not_dvd_of_prime_ne (by norm_num) hp13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h61
  · have hnot3 : ¬ 3 ∣ ArithmeticFunction.sigma 1 (13 ^ (2 * b)) := by
      intro h3
      have hmod := sigma_prime_pow_mod_of_dvd_sub (a := 2 * b) hp13 (show 3 ∣ 13 - 1 by norm_num)
      have hs0 : ArithmeticFunction.sigma 1 (13 ^ (2 * b)) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
      rw [hs0] at hmod
      exact h3e (Nat.dvd_of_mod_eq_zero hmod.symm)
    have hcop : Nat.Coprime (ArithmeticFunction.sigma 1 (13 ^ (2 * b)))
        (2 * 5 ^ k * 3 ^ (2 * a) * 13 ^ (2 * b)) := by
      have c2 : Nat.Coprime (ArithmeticFunction.sigma 1 (13 ^ (2 * b))) 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
      have c5 : Nat.Coprime (ArithmeticFunction.sigma 1 (13 ^ (2 * b))) 5 :=
        ((show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr hnot5).symm
      have c3 : Nat.Coprime (ArithmeticFunction.sigma 1 (13 ^ (2 * b))) 3 :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3).symm
      have c13 : Nat.Coprime (ArithmeticFunction.sigma 1 (13 ^ (2 * b))) 13 :=
        sigma_prime_pow_coprime hp13 (2 * b)
      exact ((c2.mul_right (c5.pow_right k)).mul_right (c3.pow_right (2 * a))).mul_right (c13.pow_right (2 * b))
    have h1 : ArithmeticFunction.sigma 1 (13 ^ (2 * b)) = 1 :=
      Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_right (by simpa using hdvd))
    have hge : 14 ≤ ArithmeticFunction.sigma 1 (13 ^ (2 * b)) := by
      rw [sigma_prime_pow_sum hp13 (2 * b)]
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (2 * b + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        exact Finset.mem_range.mpr (by omega)
      have hle := Finset.sum_le_sum_of_subset (f := fun i => 13 ^ i) hsub
      simpa using hle
    omega

private lemma eliminate_p_11 {k a b : ℕ} (hb : 1 ≤ b)
    (hdvd : ArithmeticFunction.sigma 1 (11 ^ (2 * b)) ∣ 2 * 5 ^ k * 3 ^ (2 * a) * 11 ^ (2 * b)) :
    False := by
  have hp11 : Nat.Prime 11 := by norm_num
  have hodd_s : Odd (ArithmeticFunction.sigma 1 (11 ^ (2 * b))) :=
    sigma_prime_pow_odd_of_odd hp11 (by decide) b
  have hnot2 : ¬ 2 ∣ ArithmeticFunction.sigma 1 (11 ^ (2 * b)) :=
    fun h => (Nat.not_even_iff_odd.mpr hodd_s) (even_iff_two_dvd.mpr h)
  have hnot3 : ¬ 3 ∣ ArithmeticFunction.sigma 1 (11 ^ (2 * b)) := by
    intro h3
    have hgeom := sigma_prime_pow_geom hp11 (2 * b)
    have hpow3 : 11 ^ (2 * b + 1) % 3 = 2 ^ (2 * b + 1) % 3 := by
      rw [Nat.pow_mod, show 11 % 3 = 2 by norm_num]
    have hs0 : ArithmeticFunction.sigma 1 (11 ^ (2 * b)) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
    have h1 : 11 ^ (2 * b + 1) % 3 = 1 := by
      rw [← hgeom, Nat.add_mod, Nat.mul_mod, hs0]
    rw [hpow3, odd_pow_mod_three_two b] at h1
    omega
  by_cases h5e : 5 ∣ 2 * b + 1
  · have h16105 : 16105 ∣ ArithmeticFunction.sigma 1 (11 ^ (2 * b)) := by
      rw [sigma_prime_pow_sum hp11 (2 * b)]
      simpa [Finset.sum_range_succ] using (geom_sum_dvd_mul (p := 11) h5e)
    have h3221 : 3221 ∣ 2 * 5 ^ k * 3 ^ (2 * a) * 11 ^ (2 * b) :=
      ((show 3221 ∣ 16105 by norm_num).trans h16105).trans hdvd
    exact not_dvd_of_prime_ne (by norm_num) hp11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3221
  · have hnot5 : ¬ 5 ∣ ArithmeticFunction.sigma 1 (11 ^ (2 * b)) := by
      intro h5
      have hmod := sigma_prime_pow_mod_of_dvd_sub (a := 2 * b) hp11 (show 5 ∣ 11 - 1 by norm_num)
      have hs0 : ArithmeticFunction.sigma 1 (11 ^ (2 * b)) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
      rw [hs0] at hmod
      exact h5e (Nat.dvd_of_mod_eq_zero hmod.symm)
    have hcop : Nat.Coprime (ArithmeticFunction.sigma 1 (11 ^ (2 * b)))
        (2 * 5 ^ k * 3 ^ (2 * a) * 11 ^ (2 * b)) := by
      have c2 : Nat.Coprime (ArithmeticFunction.sigma 1 (11 ^ (2 * b))) 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
      have c5 : Nat.Coprime (ArithmeticFunction.sigma 1 (11 ^ (2 * b))) 5 :=
        ((show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr hnot5).symm
      have c3 : Nat.Coprime (ArithmeticFunction.sigma 1 (11 ^ (2 * b))) 3 :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3).symm
      have c11 : Nat.Coprime (ArithmeticFunction.sigma 1 (11 ^ (2 * b))) 11 :=
        sigma_prime_pow_coprime hp11 (2 * b)
      exact ((c2.mul_right (c5.pow_right k)).mul_right (c3.pow_right (2 * a))).mul_right (c11.pow_right (2 * b))
    have h1 : ArithmeticFunction.sigma 1 (11 ^ (2 * b)) = 1 :=
      Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_right (by simpa using hdvd))
    have hge : 12 ≤ ArithmeticFunction.sigma 1 (11 ^ (2 * b)) := by
      rw [sigma_prime_pow_sum hp11 (2 * b)]
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (2 * b + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        exact Finset.mem_range.mpr (by omega)
      have hle := Finset.sum_le_sum_of_subset (f := fun i => 11 ^ i) hsub
      simpa using hle
    omega

-- ============================================================================
-- Section 3: Unconditional elimination of ω(m) = 2 and k ≥ 5 upper bound
-- ============================================================================

private lemma prod_primeFactors_pow {N : ℕ} (hN : N ≠ 0) :
    ∏ p ∈ N.primeFactors, p ^ N.factorization p = N := by
  have h := Nat.prod_factorization_pow_eq_self hN
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

private lemma card_primeFactors_ge_three_F5 {k m : ℕ}
    (hodd : Odd m) (hm : 0 < m) (hnot5 : ¬ 5 ∣ m) (h3 : 3 ∣ m)
    (hcard2 : 2 ≤ m.primeFactors.card)
    (hab : 8 * m ^ 2 < 5 * ArithmeticFunction.sigma 1 (m ^ 2))
    (heq : ArithmeticFunction.sigma 1 (5 ^ k) * ArithmeticFunction.sigma 1 (m ^ 2) =
      2 * 5 ^ k * m ^ 2) :
    3 ≤ m.primeFactors.card := by
  by_contra hlt
  have hcard_eq2 : m.primeFactors.card = 2 := by omega
  have h3_mem : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hm.ne'⟩
  have herase_card : (m.primeFactors.erase 3).card = 1 := by
    rw [Finset.card_erase_of_mem h3_mem, hcard_eq2]
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp herase_card
  have hp_in_erase : p ∈ m.primeFactors.erase 3 := by rw [hp_eq]; exact Finset.mem_singleton_self p
  obtain ⟨hp_ne3, hp_mem⟩ := Finset.mem_erase.mp hp_in_erase
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
  have hp_ne5 : p ≠ 5 := fun h => hnot5 (h ▸ hp_dvd)
  have hpf_pair : m.primeFactors = {3, p} := by
    rw [← Finset.insert_erase h3_mem, hp_eq]
  let a := m.factorization 3
  let b := m.factorization p
  have hb_pos : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
    (by simpa [Nat.support_factorization] using hp_mem))
  have hm_eq : m = 3 ^ a * p ^ b := by
    have h := prod_primeFactors_pow hm.ne'
    rw [hpf_pair, Finset.prod_pair hp_ne3.symm] at h
    exact h.symm
  have hm2_eq : m ^ 2 = 3 ^ (2 * a) * p ^ (2 * b) := by
    rw [hm_eq, mul_pow, ← pow_mul, ← pow_mul]
    rw [mul_comm a 2, mul_comm b 2]
  have hcop_3p : Nat.Coprime (3 ^ (2 * a)) (p ^ (2 * b)) :=
    ((Nat.coprime_primes Nat.prime_three hp_prime).mpr hp_ne3.symm).pow (2 * a) (2 * b)
  have hsig_m2 : ArithmeticFunction.sigma 1 (m ^ 2) =
      ArithmeticFunction.sigma 1 (3 ^ (2 * a)) * ArithmeticFunction.sigma 1 (p ^ (2 * b)) := by
    rw [hm2_eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_3p]
  have hbd : 2 * (p - 1) * ArithmeticFunction.sigma 1 (m ^ 2) < 3 * p * m ^ 2 := by
    have h3lt := sigma_prime_pow_lt Nat.prime_three (2 * a)
    have hplt := sigma_prime_pow_lt hp_prime (2 * b)
    have hmul := mul_lt_mul'' h3lt hplt (Nat.zero_le _) (Nat.zero_le _)
    rw [hsig_m2, hm2_eq]
    calc 2 * (p - 1) * (ArithmeticFunction.sigma 1 (3 ^ (2 * a)) *
            ArithmeticFunction.sigma 1 (p ^ (2 * b)))
        = ((3 - 1) * ArithmeticFunction.sigma 1 (3 ^ (2 * a))) *
            ((p - 1) * ArithmeticFunction.sigma 1 (p ^ (2 * b))) := by ring
      _ < (3 * 3 ^ (2 * a)) * (p * p ^ (2 * b)) := hmul
      _ = 3 * p * (3 ^ (2 * a) * p ^ (2 * b)) := by ring
  have hp_lt16 : p < 16 := by
    have h1 : 8 * (2 * (p - 1)) * m ^ 2 < 5 * (2 * (p - 1) * ArithmeticFunction.sigma 1 (m ^ 2)) := by
      have hpos_pm1 : 0 < 2 * (p - 1) := by have := hp_prime.two_le; omega
      have h := Nat.mul_lt_mul_of_pos_left hab hpos_pm1
      calc 8 * (2 * (p - 1)) * m ^ 2
          = 2 * (p - 1) * (8 * m ^ 2) := by ring
        _ < 2 * (p - 1) * (5 * ArithmeticFunction.sigma 1 (m ^ 2)) := h
        _ = 5 * (2 * (p - 1) * ArithmeticFunction.sigma 1 (m ^ 2)) := by ring
    have h2 : 5 * (2 * (p - 1) * ArithmeticFunction.sigma 1 (m ^ 2)) < 5 * (3 * p * m ^ 2) :=
      Nat.mul_lt_mul_of_pos_left hbd (by norm_num)
    have h3' : 16 * (p - 1) * m ^ 2 < 15 * p * m ^ 2 := by
      calc 16 * (p - 1) * m ^ 2
          = 8 * (2 * (p - 1)) * m ^ 2 := by ring
        _ < 5 * (3 * p * m ^ 2) := lt_trans h1 h2
        _ = 15 * p * m ^ 2 := by ring
    have h4 : 16 * (p - 1) < 15 * p := Nat.lt_of_mul_lt_mul_right h3'
    have := hp_prime.one_le
    omega
  have hdvd_p : ArithmeticFunction.sigma 1 (p ^ (2 * b)) ∣
      2 * 5 ^ k * 3 ^ (2 * a) * p ^ (2 * b) := by
    have h1 : ArithmeticFunction.sigma 1 (p ^ (2 * b)) ∣
        ArithmeticFunction.sigma 1 (5 ^ k) * ArithmeticFunction.sigma 1 (m ^ 2) := by
      rw [hsig_m2]
      exact ⟨ArithmeticFunction.sigma 1 (5 ^ k) * ArithmeticFunction.sigma 1 (3 ^ (2 * a)), by ring⟩
    rw [heq, hm2_eq] at h1
    simpa [mul_assoc] using h1
  have hp_cases : p = 7 ∨ p = 11 ∨ p = 13 := by
    have hge2 : 2 ≤ p := hp_prime.two_le
    have hmod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
    have hne9 : p ≠ 9 := fun h => by subst h; norm_num at hp_prime
    have hne15 : p ≠ 15 := fun h => by subst h; norm_num at hp_prime
    omega
  rcases hp_cases with rfl | rfl | rfl
  · exact eliminate_p_7 hb_pos hdvd_p
  · exact eliminate_p_11 hb_pos hdvd_p
  · exact eliminate_p_13 hb_pos hdvd_p

private lemma abundancy_upper_k_ge_five {k m : ℕ} (hk : 5 ≤ k)
    (heq : ArithmeticFunction.sigma 1 (5 ^ k) * ArithmeticFunction.sigma 1 (m ^ 2) =
      2 * 5 ^ k * m ^ 2) :
    1953 * ArithmeticFunction.sigma 1 (m ^ 2) ≤ 3125 * m ^ 2 := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hgeom := sigma_prime_pow_geom hp5 k
  have hpow : 3125 ≤ 5 ^ k := by
    calc 3125 = 5 ^ 5 := by norm_num
      _ ≤ 5 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hcoef : 1953 * (2 * 5 ^ k) ≤ 3125 * ArithmeticFunction.sigma 1 (5 ^ k) := by
    have h4 : 4 * (1953 * (2 * 5 ^ k)) ≤ 4 * (3125 * ArithmeticFunction.sigma 1 (5 ^ k)) := by
      have hl : 4 * (1953 * (2 * 5 ^ k)) = 15624 * 5 ^ k := by ring
      have hr : 4 * (3125 * ArithmeticFunction.sigma 1 (5 ^ k)) + 3125 = 15625 * 5 ^ k := by
        calc 4 * (3125 * ArithmeticFunction.sigma 1 (5 ^ k)) + 3125
            = 3125 * ((5 - 1) * ArithmeticFunction.sigma 1 (5 ^ k) + 1) := by ring
          _ = 3125 * 5 ^ (k + 1) := by rw [hgeom]
          _ = 15625 * 5 ^ k := by rw [pow_succ']; ring
      omega
    omega
  have hmul : ArithmeticFunction.sigma 1 (5 ^ k) * (1953 * ArithmeticFunction.sigma 1 (m ^ 2)) ≤
      ArithmeticFunction.sigma 1 (5 ^ k) * (3125 * m ^ 2) := by
    calc ArithmeticFunction.sigma 1 (5 ^ k) * (1953 * ArithmeticFunction.sigma 1 (m ^ 2))
        = 1953 * (ArithmeticFunction.sigma 1 (5 ^ k) * ArithmeticFunction.sigma 1 (m ^ 2)) := by ring
      _ = 1953 * (2 * 5 ^ k * m ^ 2) := by rw [heq]
      _ = (1953 * (2 * 5 ^ k)) * m ^ 2 := by ring
      _ ≤ (3125 * ArithmeticFunction.sigma 1 (5 ^ k)) * m ^ 2 := Nat.mul_le_mul_right _ hcoef
      _ = ArithmeticFunction.sigma 1 (5 ^ k) * (3125 * m ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (sigma_prime_pow_pos hp5 k)

-- ============================================================================
-- Section 4: Reduction subgoals H1, H2, and assembly theorem main
-- ============================================================================

/-- Case `k = 1` (`N = 5 * m ^ 2`) with `ω(m) ≥ 3`: `σ(5) = 6` simplifies the OPN equation
to `3 * σ(m ^ 2) = 5 * m ^ 2`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 0 < m → ¬ 5 ∣ m → 3 ∣ m →
    3 ≤ m.primeFactors.card →
    3 * ArithmeticFunction.sigma 1 (m ^ 2) ≠ 5 * m ^ 2

/-- Case `k ≥ 5` (`k % 4 = 1`) with `ω(m) ≥ 3`: the abundancy index of `m ^ 2` is pinned to
the tight interval `(8/5, 3125/1953]`. -/
def H2 : Prop :=
  ∀ k m : ℕ, k % 4 = 1 → 5 ≤ k → Odd m → 0 < m → ¬ 5 ∣ m → 3 ∣ m →
    3 ≤ m.primeFactors.card →
    8 * m ^ 2 < 5 * ArithmeticFunction.sigma 1 (m ^ 2) →
    1953 * ArithmeticFunction.sigma 1 (m ^ 2) ≤ 3125 * m ^ 2 →
    ArithmeticFunction.sigma 1 (5 ^ k) * ArithmeticFunction.sigma 1 (m ^ 2) ≠
      2 * 5 ^ k * m ^ 2

theorem main : H1 → H2 → OMA.R_mse_2960850_R1_H2_R1.H1 := by
  intro h1 h2 k m hk hodd hm hnot5 h3 hcard2 hab heq
  have hcard3 : 3 ≤ m.primeFactors.card :=
    card_primeFactors_ge_three_F5 hodd hm hnot5 h3 hcard2 hab heq
  by_cases hk1 : k = 1
  · subst hk1
    have hsig5 : ArithmeticFunction.sigma 1 (5 ^ 1) = 6 := by
      rw [sigma_prime_pow_sum (by norm_num) 1]
      norm_num [Finset.sum_range_succ]
    rw [hsig5] at heq
    have h35 : 3 * ArithmeticFunction.sigma 1 (m ^ 2) = 5 * m ^ 2 := by omega
    exact h1 m hodd hm hnot5 h3 hcard3 h35
  · have hk5 : 5 ≤ k := by omega
    have hupper := abundancy_upper_k_ge_five hk5 heq
    exact h2 k m hk hk5 hodd hm hnot5 h3 hcard3 hab hupper heq

end OMA.R_mse_2960850_R1_H2_R1_H1_R1
