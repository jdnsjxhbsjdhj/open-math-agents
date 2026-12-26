import OMAReductions.R_Erdos368_erdos_368_upper_bound_R1

namespace OMA.R_Erdos368_erdos_368_upper_bound_R1_H2_R1

/-- A divisor of a factorial power stays smooth after multiplication
by any positive integer up to the factorial cutoff. -/
def H1 : Prop :=
  ∀ B e d c : ℕ, d ∣ (Nat.factorial B) ^ e → 0 < c → c ≤ B →
    ∀ p : ℕ, p.Prime → p ∣ d * c → p ≤ B

theorem smooth_mul : H1 := by
  intro B e d c hd hc hB p hp h
  rcases hp.dvd_mul.mp h with hpd | hpc
  · exact hp.dvd_factorial.mp (hp.dvd_of_dvd_pow (dvd_trans hpd hd))
  · exact (Nat.le_of_dvd hc hpc).trans hB

/-- Seek an odd root x of unity modulo a divisor d of a factorial power.
The size window forces the quotient (x² - 1)/d to be small.
No factorization of either neighbor of x is prescribed. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ M : ℕ, ∃ B e d x : ℕ,
    M ≤ x ∧ Odd x ∧ d ∣ (Nat.factorial B) ^ e ∧
    d ∣ x ^ 2 - 1 ∧ x ^ 2 ≤ d * B + 1 ∧
    (B : ℝ) ^ k < Real.log ((↑(x / 2) : ℝ)) ^ (2 * k + 1)

theorem main : H1 → H2 → OMA.R_Erdos368_erdos_368_upper_bound_R1.H2 := by
  intro h1 h2 k hk N
  obtain ⟨B, e, d, x, hx, ⟨n, rfl⟩, hd, hdiv, hsize, hlog⟩ :=
    h2 k hk (2 * N + 3)
  have half : (2 * n + 1) / 2 = n := by omega
  rw [half] at hlog
  have hid : (2 * n + 1) ^ 2 - 1 = 4 * (n * (n + 1)) := by
    rw [show (2 * n + 1) ^ 2 = 4 * (n * (n + 1)) + 1 by ring]
    omega
  obtain ⟨c, hc⟩ := hdiv
  have hn : 0 < n := by omega
  have hpos : 0 < d * c := by rw [← hc, hid]; positivity
  have hcpos : 0 < c := Nat.pos_of_mul_pos_left hpos
  have hdpos : 0 < d := Nat.pos_of_mul_pos_right hpos
  have hcb : c ≤ B := Nat.le_of_mul_le_mul_left (by omega : d * c ≤ d * B) hdpos
  refine ⟨n, by omega, ?_⟩
  intro p hp hpn
  have hpd : p ∣ d * c := by
    rw [← hc, hid]
    exact dvd_mul_of_dvd_right hpn 4
  have hle := h1 B e d c hd hcpos hcb p hp hpd
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hle) k) hlog

end OMA.R_Erdos368_erdos_368_upper_bound_R1_H2_R1
