import FormalConjectures.Wikipedia.CarmichaelTotient

namespace OMA.R_CarmichaelTotient_carchimaelTotient_bound_R2

open CarmichaelTotient

-- Credit: @bigdegenenergy.

/-- The unbounded case of positive multiples of four not divisible by three. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n → ¬ (3 ∣ n) → CarmichaelTotientFor n

/-- The remaining bounded case, for positive multiples of twelve. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n < 10 ^ (10 ^ 10) → 12 ∣ n → CarmichaelTotientFor n

/-- For `n = 2 * k` with `k` even and not divisible by three, `3 * k`
has the same totient as `n`. -/
theorem h1_proved : H1 := by
  intro n hn h4 h3
  obtain ⟨a, ha⟩ := h4
  have hn_eq : n = 2 * (2 * a) := by omega
  rw [hn_eq] at hn h3 ⊢
  have h3k : ¬ (3 ∣ 2 * a) := fun h => h3 (dvd_mul_of_dvd_right h 2)
  have he : Even (2 * a) := even_iff_two_dvd.mpr ⟨a, rfl⟩
  refine ⟨3 * (2 * a), by omega, ?_⟩
  rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three h3k,
    Nat.totient_two_mul_of_even he]

 theorem main : H1 → H2 → type_of% @CarmichaelTotient.carchimaelTotient_bound := by
  intro h1 h2 n hn hn'
  by_cases h4 : 4 ∣ n
  · by_cases h3 : 3 ∣ n
    · have hc : Nat.Coprime 4 3 := by decide
      exact h2 n hn hn' (hc.mul_dvd_of_dvd_of_dvd h4 h3)
    · exact h1 n hn h4 h3
  · clear hn'
    by_cases hEven : Even n
    · obtain ⟨k, hk⟩ := hEven.two_dvd
      have hkOdd : Odd k := by
        apply Nat.not_even_iff_odd.mp
        intro hke
        obtain ⟨a, ha⟩ := hke.two_dvd
        exact h4 ⟨a, by omega⟩
      refine ⟨k, by omega, ?_⟩
      rw [hk, Nat.totient_two_mul_of_odd hkOdd]
    · exact carmichealTotientFor_odd (Nat.not_even_iff_odd.mp hEven)

end OMA.R_CarmichaelTotient_carchimaelTotient_bound_R2
