import OMAReductions.R_oeis_a212488_R1

namespace OMA.R_oeis_a212488_R1_H2_R1

/-- Modulo-6 twin-prime admissibility for `(5^n - k) * 5^n ± 1`: for every `6 < n`, any witness `k` making both `(5^n - k) * 5^n - 1` and `(5^n - k) * 5^n + 1` prime satisfies `k < 5^n` and `6 ∣ 5^n - k`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 6 < n → 0 < k →
    Nat.Prime ((5 ^ n - k) * 5 ^ n - 1) →
    Nat.Prime ((5 ^ n - k) * 5 ^ n + 1) →
    k < 5 ^ n ∧ 6 ∣ 5 ^ n - k

/-- Remaining twin-prime existence restricted to admissible shifts `0 < k < 5^n` with `6 ∣ 5^n - k`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n →
    ∃ k : ℕ, 0 < k ∧ k < 5 ^ n ∧ 6 ∣ 5 ^ n - k ∧
      Nat.Prime ((5 ^ n - k) * 5 ^ n - 1) ∧
      Nat.Prime ((5 ^ n - k) * 5 ^ n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a212488_R1.H2 := by
  intro h1 h2 n hn6 _
  have _ := @h1 n
  obtain ⟨k, hk0, _, _, hp1, hp2⟩ := h2 n hn6
  exact ⟨k, hk0, hp1, hp2⟩

end OMA.R_oeis_a212488_R1_H2_R1
