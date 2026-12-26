import OMAReductions.R_oeis_a260080_R1

namespace OMA.R_oeis_a260080_R1_H2_R1

open OMA.S_oeis_a260080 (prime)

/-- A second sampled prime divides the quadratic value with a positive cofactor.
Both new ranks can be taken beyond any specified bound. -/
def H1 : Prop :=
  ∀ n i : ℕ, 0 < n → 0 < i →
    let q := prime (i * n)
    2 < q → ∀ a < q, a ^ 2 % q = 2 → ∀ B : ℕ,
      ∃ t k j c : ℕ, B < k ∧ max B i < j ∧ 0 < c ∧
        prime (k * n) = a + q * t ∧
        q * t ^ 2 + 2 * a * t + a ^ 2 / q = prime (j * n) * c

/-- Lower a nonunit cofactor while preserving the given root and the two rank conditions.
The parameter and both new primes are allowed to change. -/
def H2 : Prop :=
  ∀ n i : ℕ, 0 < n → 0 < i →
    let q := prime (i * n)
    2 < q → ∀ a < q, a ^ 2 % q = 2 →
      let C := {c : ℕ | 0 < c ∧ ∃ t k j : ℕ, 0 < k ∧ i < j ∧
        prime (k * n) = a + q * t ∧
        q * t ^ 2 + 2 * a * t + a ^ 2 / q = prime (j * n) * c}
      ∀ c ∈ C, 1 < c → ∃ d ∈ C, d < c

theorem main : H1 → H2 → OMA.R_oeis_a260080_R1.H2 := by
  classical
  intro seed descend n hn i hi q hq a ha hroot
  let C := {c : ℕ | 0 < c ∧ ∃ t k j : ℕ, 0 < k ∧ i < j ∧
    prime (k * n) = a + q * t ∧
    q * t ^ 2 + 2 * a * t + a ^ 2 / q = prime (j * n) * c}
  obtain ⟨t, k, j, c, hk, hj, hc, hp, he⟩ := seed n i hn hi hq a ha hroot 0
  have hex : ∃ d, d ∈ C := ⟨c, hc, t, k, j, hk, by simpa using hj, hp, he⟩
  have hmin := Nat.find_spec hex
  have hone : Nat.find hex = 1 := by
    by_contra h
    obtain ⟨d, hd, hlt⟩ := descend n i hn hi hq a ha hroot _ hmin
      (by have := hmin.1; omega)
    exact (Nat.find_min hex hlt) hd
  rw [hone] at hmin
  obtain ⟨_, t', k', j', hk', hj', hp', he'⟩ := hmin
  exact ⟨t', k', j', hk', hj', hp', by simpa using he'.symm⟩

end OMA.R_oeis_a260080_R1_H2_R1
