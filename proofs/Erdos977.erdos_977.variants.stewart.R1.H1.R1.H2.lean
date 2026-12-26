import OMAReductions.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Lifting the exponent for `2^n - 1` at an odd prime `p`, with `d = ord_p 2`.
-/

namespace OMA.P_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H2

/-- In `ZMod p`, `p ∣ 2^k - 1` is the same as `2^k = 1`. -/
theorem dvd_iff_pow_eq_one (p k : ℕ) :
    p ∣ 2 ^ k - 1 ↔ (2 : ZMod p) ^ k = 1 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1]
  push_cast
  exact sub_eq_zero

end OMA.P_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1.H2 := by
  intro p hp hp2 n hn hdvd
  have := Fact.mk hp
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpow : (2 : ZMod p) ^ n = 1 :=
    (OMA.P_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H2.dvd_iff_pow_eq_one p n).mp hdvd
  obtain ⟨m, hm⟩ := orderOf_dvd_of_pow_eq_one hpow
  refine ⟨m, hm, ?_⟩
  set d := orderOf (2 : ZMod p) with hd
  have hd0 : d ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hm
    omega
  have hm0 : m ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hm
    omega
  have hdd : p ∣ 2 ^ d - 1 :=
    (OMA.P_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H2.dvd_iff_pow_eq_one p d).mpr
      (pow_orderOf_eq_one 2)
  have hlt : 1 < 2 ^ d := Nat.one_lt_two_pow hd0
  have hnd : ¬ p ∣ 2 ^ d := by
    intro h
    have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
    omega
  have key := padicValNat.pow_sub_pow (p := p) (x := 2 ^ d) (y := 1) hodd hlt
    (by simpa using hdd) hnd hm0
  rw [one_pow, ← pow_mul, ← hm] at key
  simpa using key
