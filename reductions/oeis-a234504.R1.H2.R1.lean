import OMAReductions.R_oeis_a234504_R1

namespace OMA.R_oeis_a234504_R1_H2_R1

/-- Any summand `m` with `5 ≤ m < n`, `4 ∣ φ(m)`, and `2^(φ(n - m) + φ(m)/4) - 5` prime
    yields a valid triple `(k, m, e)` for `n`. -/
def H1 : Prop :=
  ∀ n m : ℕ, 5 ≤ m → m < n → 4 ∣ Nat.totient m →
    (2 ^ (Nat.totient (n - m) + Nat.totient m / 4) - 5).Prime →
    ∃ k m' e : ℕ, 0 < k ∧ 0 < m' ∧ k + m' = n ∧
      4 * Nat.totient k + Nat.totient m' = 4 * e ∧ (2 ^ e - 5).Prime

/-- For every `n > 140`, there exists `5 ≤ m < n` with `4 ∣ φ(m)` and
    `2^(φ(n - m) + φ(m)/4) - 5` prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 140 < n →
    ∃ m : ℕ, 5 ≤ m ∧ m < n ∧ 4 ∣ Nat.totient m ∧
      (2 ^ (Nat.totient (n - m) + Nat.totient m / 4) - 5).Prime

theorem main : H1 → H2 → OMA.R_oeis_a234504_R1.H2 := by
  intro h1 h2 n _ h140
  obtain ⟨m, hm5, hmn, hdvd, hp⟩ := h2 n h140
  exact h1 n m hm5 hmn hdvd hp

end OMA.R_oeis_a234504_R1_H2_R1
