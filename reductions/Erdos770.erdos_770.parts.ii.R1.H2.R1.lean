import OMAReductions.R_Erdos770_erdos_770_parts_ii_R1

namespace OMA.R_Erdos770_erdos_770_parts_ii_R1_H2_R1

-- Outside a finite set, a number has either a large prime factor
-- or a prescribed power of one of the finitely many smaller primes.
def H1 : Prop :=
  ∀ (B : ℕ) (k : ℕ → ℕ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ q : ℕ, q.Prime ∧ ((B ≤ q ∧ q ∣ n) ∨ (q < B ∧ q ^ k q ∣ n))

-- Prime exponents.
def H2 : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∃ B : ℕ, ∀ q : ℕ, q.Prime → B ≤ q →
    ∃ d : ℕ, 1 < d ∧ ∀ i : ℕ, 2 ≤ i → i ≤ M → i ^ q ≡ 1 [MOD d]

-- One successful exponent on each prime-power sequence suffices.
def H3 : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∀ q : ℕ, q.Prime → ∃ k d : ℕ, 1 < d ∧
    ∀ i : ℕ, 2 ≤ i → i ≤ M → i ^ (q ^ k) ≡ 1 [MOD d]

theorem main : H1 → H2 → H3 → OMA.R_Erdos770_erdos_770_parts_ii_R1.H2 := by
  intro cover large powers M hM
  obtain ⟨B, hB⟩ := large M hM
  choose! k hk using powers M hM
  obtain ⟨N, hN⟩ := cover B k
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨q, hq, cases⟩ := hN n (by omega)
  have witness : ∃ e : ℕ, e ∣ n ∧ ∃ d : ℕ, 1 < d ∧
      ∀ i : ℕ, 2 ≤ i → i ≤ M → i ^ e ≡ 1 [MOD d] := by
    rcases cases with ⟨hb, hd⟩ | ⟨_, hd⟩
    · exact ⟨q, hd, hB q hq hb⟩
    · exact ⟨q ^ k q, hd, hk q hq⟩
  obtain ⟨e, ⟨t, rfl⟩, d, hd, hi⟩ := witness
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  have result (i : ℕ) (lo : 2 ≤ i) (up : i ≤ M) : i ^ (e * t) % p = 1 := by
    have h := ((hi i lo up).of_dvd hpd).pow t
    rw [one_pow, ← pow_mul] at h
    change i ^ (e * t) % p = 1 % p at h
    exact h.trans (Nat.mod_eq_of_lt hp.one_lt)
  refine ⟨p, hp, ?_, result⟩
  by_contra! h
  have he : e ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hn
    omega
  have z := (hi p hp.two_le h).of_dvd hpd
  change p ^ e % p = 1 % p at z
  rw [Nat.mod_eq_zero_of_dvd (dvd_pow_self p he), Nat.mod_eq_of_lt hp.one_lt] at z
  omega

end OMA.R_Erdos770_erdos_770_parts_ii_R1_H2_R1
