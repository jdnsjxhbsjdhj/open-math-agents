import OMAReductions.R_Hall_weak_hall_conjecture_R3_H2_R1
import Mathlib

/-! The factors y-z and y+z are coprime and their product is a cube.
Each is therefore a positive cube. The difference of distinct positive
cubes is at least three times the product of their cube roots. -/

theorem OMA.solution : OMA.R_Hall_weak_hall_conjecture_R3_H2_R1.H2 := by
  intro x y z hx hodd hxy hz he
  have hyz : z < y := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left h 2
    have hx3 : 0 < x ^ 3 := by positivity
    omega
  let a := y - z
  let b := y + z
  have ha : a + z = y := Nat.sub_add_cancel hyz.le
  have hb : b = a + 2 * z := by dsimp [b]; omega
  have hab : a * b = x ^ 3 := by
    rw [← ha] at he
    rw [hb]
    nlinarith
  have hc : a.Coprime b := by
    by_contra h
    obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hpx : p ∣ x := hp.dvd_of_dvd_pow (hab ▸ dvd_mul_of_dvd_left hpa b)
    have hpy2 : p ∣ 2 * y := by
      have hs : a + b = 2 * y := by dsimp [b]; omega
      rw [← hs]
      exact dvd_add hpa hpb
    rcases hp.dvd_mul.mp hpy2 with hp2 | hpy
    · have hpe : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one
      subst p
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpx)
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpx,hpy⟩) hxy
  have hunit : IsUnit (gcd a b) := by
    rw [show gcd a b = 1 from hc]
    exact isUnit_one
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow hunit hab
  have hunit' : IsUnit (gcd b a) := by rwa [gcd_comm]
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow hunit' (by rwa [mul_comm b a])
  have huv : u < v := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left h 3
    omega
  have hroot : x = u * v := by
    have hpow : x ^ 3 = (u * v) ^ 3 := by rw [← hab, hu, hv, mul_pow]
    exact Nat.pow_left_injective (by decide : 3 ≠ 0) hpow
  have hgap : 3 * u * v ≤ v ^ 3 - u ^ 3 := by
    have hdiff : 1 ≤ v - u := by omega
    have hle : 3 * u * v ≤ (v - u) * (3 * u * v) := by
      simpa using Nat.mul_le_mul_right (3 * u * v) hdiff
    have heq : v ^ 3 - u ^ 3 = (v - u) * (3 * u * v + (v - u)^2) := by
      have h' : v - u + u = v := Nat.sub_add_cancel huv.le
      rw [← h'] 
      simp only [Nat.add_sub_cancel_right]
      ring_nf
      omega
    rw [heq]
    exact hle.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have hsub : v ^ 3 - u ^ 3 = 2 * z := by omega
  rw [hroot]
  simpa only [hsub, mul_assoc] using hgap
