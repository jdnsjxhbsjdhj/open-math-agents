import OMAReductions.R_Erdos366_erdos_366_R1_H1_R2
import Mathlib.Data.ZMod.Basic

namespace OMA.R_Erdos366_erdos_366_R1_H1_R2_H2_R1

/-- A divisor of a power has no new primes. -/
def H1 : Prop :=
  ∀ k m x n : ℕ, x ^ k ∣ n → n ∣ x ^ m → k.Full n

/-- Search only over the two bases. The least inverse of v³ modulo u²
determines the multiplier t. The two upper divisibilities restrict
the excess prime exponents on both sides. -/
def H2 : Prop :=
  ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ Nat.Coprime (v ^ 3) (u ^ 2) ∧
    let t := ((↑(v ^ 3 : ℕ) : ZMod (u ^ 2))⁻¹).val
    t ∣ v ^ 2 ∧ v ^ 3 * t - 1 ∣ u ^ 3

theorem sandwich : H1 := by
  intro k m x n hlo hhi p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpx := hprime.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hhi)
  exact dvd_trans (pow_dvd_pow_of_dvd hpx k) hlo

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_R1_H1_R2.H2 := by
  rintro h ⟨u, v, hu, hv, hcop, ht⟩
  let t := ((↑(v ^ 3 : ℕ) : ZMod (u ^ 2))⁻¹).val
  change t ∣ v ^ 2 ∧ v ^ 3 * t - 1 ∣ u ^ 3 at ht
  have htpos := Nat.pos_of_dvd_of_pos ht.1 (by positivity)
  have hv3 : 1 < v ^ 3 := one_lt_pow₀ hv (by decide)
  have hprod : 1 < v ^ 3 * t := lt_of_lt_of_le hv3 (Nat.le_mul_of_pos_right _ htpos)
  haveI : NeZero (u ^ 2) := ⟨by positivity⟩
  have hd : u ^ 2 ∣ v ^ 3 * t - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hprod.le, Nat.cast_mul, Nat.cast_one]
    unfold t
    rw [ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one _ hcop, sub_self]
  apply OMA.R_Erdos366_erdos_366_R1_H1_R2.sharpened_of_mordell
  apply OMA.R_Erdos366_erdos_366_R1.point_of_witness (n := v ^ 3 * t - 1) (by omega)
  · exact h 2 3 u _ hd ht.2
  · rw [Nat.sub_add_cancel hprod.le]
    apply h 3 5 v _ (dvd_mul_right _ _)
    rw [show v ^ 5 = v ^ 3 * v ^ 2 by ring]
    exact mul_dvd_mul_left _ ht.1

end OMA.R_Erdos366_erdos_366_R1_H1_R2_H2_R1
