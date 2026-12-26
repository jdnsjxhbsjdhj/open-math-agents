import OMAReductions.R_oeis_a294925_R1_H2_R1
import Mathlib

private lemma prime_dvd_two_mul {p r : ℕ} (hp : p.Prime) (hpr : r.Prime) (hd : p ∣ 2 * r) :
    p = 2 ∨ p = r := by
  rcases hp.dvd_mul.mp hd with h2 | hr
  · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hp.ne_one)
  · exact Or.inr (((Nat.dvd_prime hpr).mp hr).resolve_left hp.ne_one)

private lemma check_two_prime {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (hqB : (q + 2 * r).Prime)
    (h2 : (2 + (2 * r / 2) * q).Prime) (hrq : (r + (2 * r / r) * q).Prime) :
    ∃ q' : ℕ, q'.Prime ∧ (q' + 2 * r).Prime ∧
      ∀ p : ℕ, p.Prime → p ∣ 2 * r → (p + (2 * r / p) * q').Prime := by
  refine ⟨q, hq, hqB, fun p hp hpd => ?_⟩
  rcases prime_dvd_two_mul hp hr hpd with rfl | rfl
  · exact h2
  · exact hrq

theorem OMA.solution : OMA.R_oeis_a294925_R1_H2_R1.H1 := by
  intro B hB hhi evenB hsf _
  obtain ⟨m, rfl⟩ := evenB
  have hm_lo : 1 ≤ m := by omega
  have hm_hi : m ≤ 17 := by omega
  have not_sqf (d : ℕ) (hd : d * d ∣ 2 * m) (hd1 : 1 < d) : False := by
    have := Nat.isUnit_iff.mp (hsf d hd)
    omega
  interval_cases m
  · refine ⟨3, by norm_num, by norm_num, fun p hp hpd => ?_⟩
    have : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp (by simpa using hpd)).resolve_left hp.ne_one
    subst this; norm_num
  · exact False.elim (not_sqf 2 (by decide) (by decide))
  · exact check_two_prime (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact False.elim (not_sqf 2 (by decide) (by decide))
  · exact check_two_prime (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact False.elim (not_sqf 2 (by decide) (by decide))
  · exact check_two_prime (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact False.elim (not_sqf 2 (by decide) (by decide))
  · exact False.elim (not_sqf 3 (by decide) (by decide))
  · exact False.elim (not_sqf 2 (by decide) (by decide))
  · exact check_two_prime (q := 109) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact False.elim (not_sqf 2 (by decide) (by decide))
  · exact check_two_prime (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact False.elim (not_sqf 2 (by decide) (by decide))
  · refine ⟨7, by norm_num, by norm_num, fun p hp hpd => ?_⟩
    have hle : p ≤ 30 := Nat.le_of_dvd (by decide) hpd
    have hp2 := hp.two_le
    have h235 : p = 2 ∨ p = 3 ∨ p = 5 := by
      rcases hp.dvd_mul.mp (show p ∣ 6 * 5 by simpa using hpd) with h6 | h5
      · rcases prime_dvd_two_mul hp (by norm_num : Nat.Prime 3) (by simpa using h6) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (((Nat.dvd_prime (by norm_num)).mp h5).resolve_left hp.ne_one))
    rcases h235 with rfl | rfl | rfl <;> norm_num
  · exact False.elim (not_sqf 2 (by decide) (by decide))
  · exact check_two_prime (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
