import OMAReductions.R_Erdos141_erdos_141_variants_eleven_R1

namespace OMA.R_Erdos141_erdos_141_variants_eleven_R1_H2_R1

/-- Finite CRT construction. Take b congruent to 1 modulo 2310 and to
-t modulo a distinct prime above 23100 for each intervening offset t.
Take a to be 2310 times the product of those primes. -/
def H1 : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 2310 ∣ a ∧
    (∀ i : ℕ, i < 11 → Nat.Coprime a (b + i * 2310)) ∧
    (∀ t : ℕ, t < 23100 → ¬ 2310 ∣ t → 1 < Nat.gcd a (b + t))

/-- Restricted Dickson conjecture for eleven parallel linear forms.
Primes dividing a are handled by coprimality. Every other prime
exceeds eleven and hence has more residues than forbidden classes. -/
def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → 2310 ∣ a →
    (∀ i : ℕ, i < 11 → Nat.Coprime a (b + i * 2310)) →
    ∃ n : ℕ, 11 < n ∧ ∀ i : ℕ, i < 11 → Nat.Prime (a * n + (b + i * 2310))

theorem main : H1 → H2 → OMA.R_Erdos141_erdos_141_variants_eleven_R1.H2 := by
  intro hcrt hprime
  obtain ⟨a, b, ha, hd, hc, hg⟩ := hcrt
  obtain ⟨n, hn, hp⟩ := hprime a b ha hd hc
  have hlarge : 11 < a * n := by
    have := Nat.mul_le_mul_right n ha
    omega
  have hab : a < a * n := by
    have := Nat.mul_le_mul_left a (show 2 ≤ n by omega)
    omega
  refine ⟨a * n + b, 1, by omega, by decide, ?_, ?_⟩
  · intro i hi
    simpa only [Nat.mul_one, Nat.add_assoc] using hp i hi
  intro i hi m hl hu hm
  simp only [Nat.mul_one] at hl hu
  let t := m - (a * n + b)
  have ht : ¬ 2310 ∣ t := by
    rintro ⟨j, hj⟩
    dsimp [t] at hj
    omega
  have hgt := hg t (by dsimp [t]; omega) ht
  have hdiv : Nat.gcd a (b + t) ∣ m := by
    have he : m = a * n + (b + t) := by dsimp [t]; omega
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)
  have hle := Nat.le_of_dvd ha (Nat.gcd_dvd_left a (b + t))
  rcases (Nat.dvd_prime hm).mp hdiv with h | h <;> omega

end OMA.R_Erdos141_erdos_141_variants_eleven_R1_H2_R1
