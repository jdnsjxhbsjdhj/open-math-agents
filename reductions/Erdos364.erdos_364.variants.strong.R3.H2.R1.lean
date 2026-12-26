import OMAReductions.R_Erdos364_erdos_364_variants_strong_R3

namespace OMA.R_Erdos364_erdos_364_variants_strong_R3_H2_R1

/-- An elementary bound on the radical of any square times a divisor of its root. -/
def H1 : Prop :=
  ∀ X S d : ℕ, 0 < X → 0 < S → S ∣ X → Squarefree d → d ∣ X ^ 2 * S →
    d ^ 2 ≤ X ^ 2 * S

/-- Uniform radical growth for split monic cubics with two small shifts.
The threshold is allowed polynomial dependence on the diameter of the roots. -/
def H2 : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ N : ℕ, ∀ a i j : ℕ, N ≤ a → 0 < i → i < j → j ^ m ≤ a →
    ∃ d : ℕ, Squarefree d ∧ d ∣ a * (a + i) * (a + j) ∧ a ^ 7 < d ^ 4

theorem radical_bound : H1 := by
  intro X S d hX hS hSX hd h
  have hcube : d ∣ X ^ 3 := by
    rw [show X ^ 3 = X ^ 2 * X by ring]
    exact dvd_trans h (mul_dvd_mul_left _ hSX)
  have hle := Nat.le_of_dvd hX ((hd.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp hcube)
  exact le_trans (Nat.pow_le_pow_left hle 2) (Nat.le_mul_of_pos_right _ hS)

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_variants_strong_R3.H2 := by
  rintro bound ⟨m, hm, N, growth⟩
  refine ⟨1 / (m : ℝ), by positivity, max N 16, ?_⟩
  intro a b c s t u x y z hN hab hbc hw _ _ _ _ _ _ _ _ _ hx hy hz hs ht hu h1 h2 h3
  have ha : 16 ≤ a := le_of_max_le_right hN
  have hprod : (x * y * z) ^ 2 * (s * t * u) = a * b * c := by
    rw [← hx, ← hy, ← hz]
    ring
  have hgap : a < (c - a) ^ m := by
    by_contra! hsmall
    obtain ⟨d, hd, hdvd, hbig⟩ :=
      growth a (b - a) (c - a) (le_of_max_le_left hN) (by omega) (by omega) hsmall
    rw [Nat.add_sub_of_le hab.le, Nat.add_sub_of_le (hab.trans hbc).le, ← hprod] at hdvd
    have hX : 0 < x * y * z := by
      by_contra! h
      rw [show x * y * z = 0 by omega, zero_pow (by decide : 2 ≠ 0), zero_mul] at hprod
      have : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      omega
    have hle := bound _ _ d hX (by positivity) (mul_dvd_mul (mul_dvd_mul hs ht) hu) hd hdvd
    rw [hprod] at hle
    have hb : b ≤ 2 * a := by omega
    have hupper : d ^ 2 ≤ a * (2 * a) * (2 * a) := hle.trans (by gcongr)
    apply hbig.not_ge
    calc
      d ^ 4 = (d ^ 2) ^ 2 := by ring
      _ ≤ (a * (2 * a) * (2 * a)) ^ 2 := Nat.pow_le_pow_left hupper _
      _ = 16 * a ^ 6 := by ring
      _ ≤ a * a ^ 6 := Nat.mul_le_mul_right _ ha
      _ = a ^ 7 := by ring
  have hr : (a : ℝ) < ((c - a : ℕ) : ℝ) ^ m := by exact_mod_cast hgap
  have ht' := Real.rpow_lt_rpow (Nat.cast_nonneg a) hr
    (by positivity : (0 : ℝ) < 1 / (m : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel (by positivity : (m : ℝ) ≠ 0), Real.rpow_one,
    Nat.cast_sub (hab.trans hbc).le] at ht'
  exact ht'

end OMA.R_Erdos364_erdos_364_variants_strong_R3_H2_R1
