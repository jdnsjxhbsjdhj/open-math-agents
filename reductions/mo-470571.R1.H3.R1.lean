import OMAReductions.R_mo_470571_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of mo-470571.R1.H3:
-- Splits the even non-power-of-two regime n > 1000 into:
-- H1: bounded even range 1000 < n <= 5000 (via 2 * (n^4 + 1) <= J (n^4 + 1)),
-- H2: prime regime p = n^4 + 1 (n > 5000) is not a Wieferich prime,
-- H3: prime regime p = n^4 + 1 (n > 5000) with Fermat quotient 1 satisfies J (n^2 + 1) < p,
-- H4: composite regime n^4 + 1 (n > 5000).
-- For prime p = n^4 + 1, Fermat's Little Theorem forces p | J p; hence J p = p * q,
-- where q = 0 is ruled out by H2, q = 1 by H3, and q >= 2 by (n^2 + 1)^2 < 2 * (n^4 + 1).

namespace OMA.R_mo_470571_R1_H3_R1
open OMA.S_mo_470571

/-- Bounded even cases: every even n with 1000 < n <= 5000 satisfies 2 * (n^4 + 1) <= J (n^4 + 1). -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 5000 → Even n → 2 * (n ^ 4 + 1) ≤ J (n ^ 4 + 1)

/-- Non-Wieferich prime regime: no prime p = n^4 + 1 (even n > 5000, n != 2^k)
    satisfies p^2 | 2^(n^4) - 1. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → Even n → (∀ k : ℕ, n ≠ 2 ^ k) → (n ^ 4 + 1).Prime →
    ¬ ((n ^ 4 + 1) ^ 2 ∣ 2 ^ (n ^ 4) - 1)

/-- Fermat-quotient-1 prime regime: if p = n^4 + 1 is prime (even n > 5000, n != 2^k)
    and 2^(n^4) % p^2 = n^4 + 2 (so J p = p), then J (n^2 + 1) < n^4 + 1. -/
def H3 : Prop :=
  ∀ n : ℕ, 5000 < n → Even n → (∀ k : ℕ, n ≠ 2 ^ k) → (n ^ 4 + 1).Prime →
    2 ^ (n ^ 4) % (n ^ 4 + 1) ^ 2 = n ^ 4 + 2 → J (n ^ 2 + 1) < n ^ 4 + 1

/-- Composite regime: even n > 5000 (n != 2^k) with composite n^4 + 1. -/
def H4 : Prop :=
  ∀ n : ℕ, 5000 < n → Even n → (∀ k : ℕ, n ≠ 2 ^ k) → ¬ (n ^ 4 + 1).Prime →
    J (n ^ 2 + 1) < J (n ^ 4 + 1)

private lemma lt_of_two_mul_le (n : ℕ) (hn : 2 ≤ n)
    (hJ : 2 * (n ^ 4 + 1) ≤ J (n ^ 4 + 1)) : J (n ^ 2 + 1) < J (n ^ 4 + 1) := by
  have hlt1 : J (n ^ 2 + 1) < (n ^ 2 + 1) ^ 2 := by
    unfold J
    exact Nat.mod_lt _ (by positivity)
  have hn2 : 4 ≤ n ^ 2 := by nlinarith
  have hn4 : 4 * n ^ 2 ≤ n ^ 4 := by nlinarith
  have hlt2 : (n ^ 2 + 1) ^ 2 < 2 * (n ^ 4 + 1) := by nlinarith
  omega

private lemma prime_dvd_pow_sub_one (n : ℕ) (hn : 2 ≤ n) (hp : (n ^ 4 + 1).Prime) :
    (n ^ 4 + 1) ∣ 2 ^ (n ^ 4) - 1 := by
  have : Fact (n ^ 4 + 1).Prime := ⟨hp⟩
  have hne : ((2 : ℕ) : ZMod (n ^ 4 + 1)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have hle : n ^ 4 + 1 ≤ 2 := Nat.le_of_dvd (by decide) hd
    have h16 : 2 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn 4
    omega
  have hflt : ((2 : ℕ) : ZMod (n ^ 4 + 1)) ^ ((n ^ 4 + 1) - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one hne
  have hsub : (n ^ 4 + 1) - 1 = n ^ 4 := Nat.add_sub_cancel _ 1
  rw [hsub] at hflt
  have hcast : ((2 ^ (n ^ 4) - 1 : ℕ) : ZMod (n ^ 4 + 1)) = 0 := by
    have hge : 1 ≤ 2 ^ (n ^ 4) := Nat.one_le_pow _ _ (by decide)
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_one, hflt, sub_self]
  exact (ZMod.natCast_eq_zero_iff _ _).mp hcast

private lemma dvd_J_of_dvd_pow_sub_one {p : ℕ} (hdvd : p ∣ 2 ^ (p - 1) - 1) :
    p ∣ J p := by
  unfold J
  have hdiv : p ^ 2 * ((2 ^ (p - 1) - 1) / p ^ 2) + (2 ^ (p - 1) - 1) % p ^ 2 =
      2 ^ (p - 1) - 1 := Nat.div_add_mod _ _
  have hp_sq : p ∣ p ^ 2 * ((2 ^ (p - 1) - 1) / p ^ 2) :=
    dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _
  have hsum : p ∣ p ^ 2 * ((2 ^ (p - 1) - 1) / p ^ 2) + (2 ^ (p - 1) - 1) % p ^ 2 := by
    rwa [hdiv]
  exact (Nat.dvd_add_right hp_sq).mp hsum

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_470571_R1.H3 := by
  intro h1 h2 h3 h4 n hn heven hpow
  by_cases hle : n ≤ 5000
  · exact lt_of_two_mul_le n (by omega) (h1 n hn hle heven)
  · have hgt : 5000 < n := Nat.lt_of_not_le hle
    by_cases hp : (n ^ 4 + 1).Prime
    · set p := n ^ 4 + 1 with hp_def
      have hp_dvd : p ∣ 2 ^ (n ^ 4) - 1 := prime_dvd_pow_sub_one n (by omega) hp
      have hp_dvd_J : p ∣ J p := by
        apply dvd_J_of_dvd_pow_sub_one
        simpa [p] using hp_dvd
      obtain ⟨q, hq⟩ := hp_dvd_J
      rcases q with _ | _ | q
      · exfalso
        have hJ0 : (2 ^ (n ^ 4) - 1) % p ^ 2 = 0 := by
          simpa [J, p] using hq
        exact h2 n hgt heven hpow hp (Nat.dvd_of_mod_eq_zero hJ0)
      · have hJp : J p = p := by simpa using hq
        have hmod1 : (2 ^ (n ^ 4) - 1) % p ^ 2 = p := by
          simpa [J, p] using hJp
        have hge : 1 ≤ 2 ^ (n ^ 4) := Nat.one_le_pow _ _ (by decide)
        have hp2 : 2 ≤ p := hp.two_le
        have hlt_sq : p + 1 < p ^ 2 := by nlinarith
        have hpow_mod : 2 ^ (n ^ 4) % p ^ 2 = n ^ 4 + 2 := by
          have hadd : 2 ^ (n ^ 4) = (2 ^ (n ^ 4) - 1) + 1 := (Nat.sub_add_cancel hge).symm
          rw [hadd, Nat.add_mod, hmod1, Nat.mod_eq_of_lt (by omega : 1 < p ^ 2),
            Nat.mod_eq_of_lt hlt_sq]
        rw [hJp]
        exact h3 n hgt heven hpow hp hpow_mod
      · have h2le : 2 * p ≤ J p := by
          rw [hq]
          nlinarith
        exact lt_of_two_mul_le n (by omega) h2le
    · exact h4 n hgt heven hpow hp

end OMA.R_mo_470571_R1_H3_R1
