import OMAReductions.R_oeis_a082613_R1_H2_R1
import Mathlib

-- Credit: @sdphadke

/-!
# Proof of oeis-a082613.R1.H2.R1.H1 (exponents 51 to 80)

Let p be one of 5, 7, 11, 13, 17, 19 and let P be a palindrome with p ^ n dividing P.
Then P is at least p ^ n, so P is at least 5 ^ n. It is therefore enough to give,
for each n from 51 to 80, a palindrome y with 2 ^ n dividing y and y at most 5 ^ n.
Three witnesses cover the range in bands [a, b]: each y is a palindrome, divisible
by 2 ^ b and at most 5 ^ a, so it serves every n in [a, b]. The kernel checks each
witness by decide. The witnesses were found by lattice reduction.
-/

-- Credit: @bigdegenenergy

open OMA.S_oeis_a082613

namespace OMA.P082613Band51

theorem band_witness {n a b y : ℕ} (ha : a ≤ n) (hb : n ≤ b)
    (cert : 0 < y ∧ (Nat.digits 10 y).reverse = Nat.digits 10 y ∧
      y % (2 ^ b) = 0 ∧ y ≤ 5 ^ a) :
    ∃ w : ℕ, 0 < w ∧ IsDecimalPalindrome w ∧ 2 ^ n ∣ w ∧ w ≤ 5 ^ n :=
  ⟨y, cert.1, cert.2.1, (pow_dvd_pow 2 hb).trans (Nat.dvd_of_mod_eq_zero cert.2.2.1),
    cert.2.2.2.trans (Nat.pow_le_pow_right (by decide) ha)⟩

end OMA.P082613Band51

theorem OMA.solution : OMA.R_oeis_a082613_R1_H2_R1.H1 := by
  intro n p P hn hmax hp hP _ _ hdvd
  have witnesses : ∃ w : ℕ, 0 < w ∧ IsDecimalPalindrome w ∧ 2 ^ n ∣ w ∧ w ≤ 5 ^ n := by
    by_cases h63 : n ≤ 63
    · exact OMA.P082613Band51.band_witness (a := 51) (b := 63)
        (y := 426451063923836058850638329360154624) (by omega) h63 (by decide)
    by_cases h76 : n ≤ 76
    · exact OMA.P082613Band51.band_witness (a := 64) (b := 76)
        (y := 405506574301391965387171783569193103475605504) (by omega) h76 (by decide)
    exact OMA.P082613Band51.band_witness (a := 77) (b := 80)
      (y := 238428652547943966646945424424549646669349745256824832) (by omega) hmax (by decide)
  obtain ⟨w, hw, hpal, hdiv, hle⟩ := witnesses
  have hp5 : 5 ≤ p := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  exact ⟨w, hw, hpal, hdiv, hle.trans ((Nat.pow_le_pow_left hp5 n).trans (Nat.le_of_dvd hP hdvd))⟩
