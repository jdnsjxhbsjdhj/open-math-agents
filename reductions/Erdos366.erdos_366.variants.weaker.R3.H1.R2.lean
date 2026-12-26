import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R3

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R2

/- For fixed coprime bases a,b the two multipliers are determined by
modular inversion. Search for inverses that divide the respective squares.
The exponents 3,4,5 suffice to generate every exponent at least three. -/
def H1 : Prop :=
  ∃ a b u v : ℕ, 1 < a ∧ 1 < b ∧ a.Coprime b ∧
    0 < u ∧ u < b^3 ∧ v < a^3 ∧
    u ∣ a^2 ∧ v ∣ b^2 ∧
    b^3 ∣ a^3*u + 1 ∧ b^3*v % (a^3) = 1

/-- A divisor of the square introduces no new primes into the cube. -/
def H2 : Prop :=
  ∀ x t : ℕ, t ∣ x^2 → Nat.Full 3 (x^3*t)

theorem divisor_certificate : H2 := by
  intro x t ht p hp
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hx : p ∣ x := by
    rcases hprime.dvd_mul.mp hd with h | h
    · exact hprime.dvd_of_dvd_pow h
    · exact hprime.dvd_of_dvd_pow (h.trans ht)
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx 3) _

/-- Both residues lift to the same integer in the fundamental interval. -/
theorem lift_residues {A B u v : ℕ} (ha : 1 < A) (hc : A.Coprime B)
    (hu : u < B) (hv : v < A) (hd : B ∣ A*u + 1) (hr : B*v % A = 1) :
    A*u + 1 = B*v := by
  have hmod : A*u + 1 ≡ B*v [MOD A] := by
    change (A*u + 1) % A = B*v % A
    rw [hr, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  have hb : A*u + 1 ≡ B*v [MOD B] := by
    change (A*u + 1) % B = B*v % B
    rw [Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_zero_of_dvd (dvd_mul_right B v)]
  have h := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hmod, hb⟩
  have hl : A*u + 1 < A*B := by
    have hle := Nat.mul_le_mul_left A hu
    rw [Nat.mul_succ] at hle
    omega
  have hr' : B*v < A*B := by
    rw [mul_comm A B]
    exact Nat.mul_lt_mul_of_pos_left hv (by omega)
  exact h.eq_of_lt_of_lt hl hr'

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R3.H1 := by
  rintro ⟨a,b,u,v,ha,hb,hc,hu,hub,hva,hua,hvb,hd,hr⟩ cert
  have he := lift_residues (one_lt_pow₀ ha (by decide : 3 ≠ 0))
    ((hc.pow_left 3).pow_right 3) hub hva hd hr
  apply OMA.R_Erdos366_erdos_366_variants_weaker_R3.point_of_pair
    (by positivity : 0 < a^3*u) (cert a u hua)
  rw [he]
  exact cert b v hvb

end OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R2
