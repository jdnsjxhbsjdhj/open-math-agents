import OMAReductions.R_Erdos873_erdos_873_R2_H2_R1_H2_R1

/-!
Split tail 4 ≤ d at d = 304.
-/

namespace OMA.R_Erdos873_erdos_873_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≤ 304 → ∃ C : ℕ, ∀ (L u R : ℕ), 0 < u → u ≤ L → L ≤ R ^ d → 2 ≤ R →
    (L.divisors.filter (fun e => u ≤ e ∧ e ≤ u + u / R)).card ≤ C

/-! ## Prime-wise estimate: `gcd (lcm a b) c` divides `gcd a c * gcd b c` -/

/-- `gcd (lcm a b) c ∣ gcd a c * gcd b c` for positive `a, b, c` (prime-wise:
`min (max α β) γ ≤ min α γ + min β γ`). -/

def H2 : Prop :=
  ∀ d : ℕ, 304 < d → ∃ C : ℕ, ∀ (L u R : ℕ), 0 < u → u ≤ L → L ≤ R ^ d → 2 ≤ R →
    (L.divisors.filter (fun e => u ≤ e ∧ e ≤ u + u / R)).card ≤ C

/-! ## Prime-wise estimate: `gcd (lcm a b) c` divides `gcd a c * gcd b c` -/

/-- `gcd (lcm a b) c ∣ gcd a c * gcd b c` for positive `a, b, c` (prime-wise:
`min (max α β) γ ≤ min α γ + min β γ`). -/

theorem main : H1 → H2 → OMA.R_Erdos873_erdos_873_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 304
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_Erdos873_erdos_873_R2_H2_R1_H2_R1_H2_R1
