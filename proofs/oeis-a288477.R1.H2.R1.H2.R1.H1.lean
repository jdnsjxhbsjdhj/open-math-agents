import OMAReductions.R_oeis_a288477_R1_H2_R1_H2_R1

/-!
# Proof of `oeis-a288477.R1.H2.R1.H2.R1.H1`

For `m = 123685549482` and `k = 8`, we have `m + 2^8 + 1 = 123685549739`, which is prime
by Lucas's primality test with base `2` and factorization `123685549738 = 2 * 9677 * 6390697`.
Hence `Good 123685549482` is false.
-/

private def powMod (a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | _ + 1, 0, _ => 1
  | fuel + 1, e + 1, m =>
    let half := powMod a fuel ((e + 1) / 2) m
    let sq := (half * half) % m
    if (e + 1) % 2 = 0 then sq else (sq * a) % m

private lemma powMod_cast (a fuel e m : ℕ) (h : e < 2 ^ fuel) :
    ((powMod a fuel e m : ℕ) : ZMod m) = ((a : ZMod m) ^ e) := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by omega
    subst he; simp [powMod]
  | succ fuel ih =>
    cases e with
    | zero => simp [powMod]
    | succ e' =>
      have hdiv : (e' + 1) / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih' := ih ((e' + 1) / 2) hdiv
      rw [powMod]
      split_ifs with heven
      · rw [ZMod.natCast_mod, Nat.cast_mul, ih', ← pow_add,
          show (e' + 1) / 2 + (e' + 1) / 2 = e' + 1 by omega]
      · rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ih',
          ← pow_add, ← pow_succ, show (e' + 1) / 2 + (e' + 1) / 2 + 1 = e' + 1 by omega]

private lemma zmod_pow_ne_one {a : ℕ} (fuel : ℕ) {e m : ℕ} [NeZero m] (hm : 1 < m)
    (hf : e < 2 ^ fuel) (hne : powMod a fuel e m ≠ 1) (hlt : powMod a fuel e m < m) :
    ((a : ZMod m) ^ e) ≠ 1 := by
  rw [← powMod_cast a fuel e m hf]
  intro heq
  have hv := congrArg ZMod.val heq
  have h1 : (1 : ZMod m).val = 1 := by simpa using ZMod.val_natCast_of_lt hm
  rw [ZMod.val_natCast_of_lt hlt, h1] at hv
  exact hne hv

private lemma prime_9677 : Nat.Prime 9677 := by norm_num

private lemma prime_6390697 : Nat.Prime 6390697 := by
  refine lucas_primality 6390697 (5 : ZMod 6390697) ?_ ?_
  · change ((5 : ℕ) : ZMod 6390697) ^ 6390696 = 1
    rw [← powMod_cast 5 23 6390696 6390697 (by decide)]
    have h : powMod 5 23 6390696 6390697 = 1 := by decide
    rw [h]; norm_num
  · intro q hq hqd
    rw [show 6390697 - 1 = 2 ^ 3 * 3 * 13 * 20483 by norm_num] at hqd
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 20483 := by
      rcases hq.dvd_mul.mp hqd with h123 | h4
      · rcases hq.dvd_mul.mp h123 with h12 | h3
        · rcases hq.dvd_mul.mp h12 with h1 | h2
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1))
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h2))
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3)))
      · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4)))
    rcases hq_mem with rfl | rfl | rfl | rfl
    · change ((5 : ℕ) : ZMod 6390697) ^ 3195348 ≠ 1
      exact zmod_pow_ne_one 23 (by norm_num) (by decide) (by decide) (by decide)
    · change ((5 : ℕ) : ZMod 6390697) ^ 2130232 ≠ 1
      exact zmod_pow_ne_one 23 (by norm_num) (by decide) (by decide) (by decide)
    · change ((5 : ℕ) : ZMod 6390697) ^ 491592 ≠ 1
      exact zmod_pow_ne_one 23 (by norm_num) (by decide) (by decide) (by decide)
    · change ((5 : ℕ) : ZMod 6390697) ^ 312 ≠ 1
      exact zmod_pow_ne_one 23 (by norm_num) (by decide) (by decide) (by decide)

private lemma prime_target : Nat.Prime 123685549739 := by
  refine lucas_primality 123685549739 (2 : ZMod 123685549739) ?_ ?_
  · change ((2 : ℕ) : ZMod 123685549739) ^ 123685549738 = 1
    rw [← powMod_cast 2 38 123685549738 123685549739 (by decide)]
    have h : powMod 2 38 123685549738 123685549739 = 1 := by decide
    rw [h]; norm_num
  · intro q hq hqd
    rw [show 123685549739 - 1 = 2 * 9677 * 6390697 by norm_num] at hqd
    have hq_mem : q = 2 ∨ q = 9677 ∨ q = 6390697 := by
      rcases hq.dvd_mul.mp hqd with h12 | h3
      · rcases hq.dvd_mul.mp h12 with h2 | h9
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq prime_9677).mp h9))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq prime_6390697).mp h3))
    rcases hq_mem with rfl | rfl | rfl
    · change ((2 : ℕ) : ZMod 123685549739) ^ 61842774869 ≠ 1
      exact zmod_pow_ne_one 38 (by norm_num) (by decide) (by decide) (by decide)
    · change ((2 : ℕ) : ZMod 123685549739) ^ 12781394 ≠ 1
      exact zmod_pow_ne_one 38 (by norm_num) (by decide) (by decide) (by decide)
    · change ((2 : ℕ) : ZMod 123685549739) ^ 19354 ≠ 1
      exact zmod_pow_ne_one 38 (by norm_num) (by decide) (by decide) (by decide)

theorem OMA.solution : OMA.R_oeis_a288477_R1_H2_R1_H2_R1.H1 := by
  rintro m _ _ _ rfl hgood
  have h8 := (hgood.2 8 (by decide)).1.2
  have heq : 123685549482 + 2 ^ 8 + 1 = 123685549739 := by norm_num
  rw [heq] at h8
  exact h8 prime_target
