import OMAReductions.R_oeis_a295124_R1_H2_R1
import Mathlib

private lemma check_prime_k {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hgt : p < q)
    (h1a : (2 + p * q).Prime) (h1b : (2 * q + p).Prime)
    (h2a : (2 * p + q).Prime) (h2b : (2 * p * q + 1).Prime) :
    ∃ q' : ℕ, q'.Prime ∧ p < q' ∧ ∀ d e : ℕ, p = d * e → (2 * d + e * q').Prime ∧ (2 * d * q' + e).Prime := by
  refine ⟨q, hq, hgt, fun d e hde => ?_⟩
  rcases (Nat.dvd_prime hp).mp ⟨e, hde⟩ with rfl | rfl
  · have : e = p := by omega
    subst this; simpa using ⟨h1a, h1b⟩
  · have : e = 1 := by nlinarith [hp.two_le]
    subst this; simpa using ⟨h2a, h2b⟩

private lemma check_pq_k {p r q : ℕ} (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (hgt : p * r < q)
    (h1 : (2 + p * r * q).Prime ∧ (2 * q + p * r).Prime)
    (h2 : (2 * p + r * q).Prime ∧ (2 * p * q + r).Prime)
    (h3 : (2 * r + p * q).Prime ∧ (2 * r * q + p).Prime)
    (h4 : (2 * (p * r) + q).Prime ∧ (2 * (p * r) * q + 1).Prime) :
    ∃ q' : ℕ, q'.Prime ∧ p * r < q' ∧
      ∀ d e : ℕ, p * r = d * e → (2 * d + e * q').Prime ∧ (2 * d * q' + e).Prime := by
  refine ⟨q, hq, hgt, fun d e hde => ?_⟩
  have hd : d ∣ p * r := ⟨e, hde⟩
  have hcases : d = 1 ∨ d = p ∨ d = r ∨ d = p * r := by
    by_cases hpd : p ∣ d
    · obtain ⟨c, rfl⟩ := hpd
      have hc : c ∣ r := Nat.dvd_of_mul_dvd_mul_left hp.pos (by simpa [mul_assoc] using hd)
      rcases (Nat.dvd_prime hr).mp hc with rfl | rfl
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · have hdr : d ∣ r := (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd
      rcases (Nat.dvd_prime hr).mp hdr with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
  rcases hcases with rfl | rfl | rfl | rfl
  · have : e = p * r := by omega
    subst this; simpa using h1
  · have : e = r := Nat.eq_of_mul_eq_mul_left hp.pos hde.symm
    subst this; simpa using h2
  · have : e = p := Nat.eq_of_mul_eq_mul_right hr.pos (by linarith)
    subst this; simpa using h3
  · have hpos : 0 < p * r := Nat.mul_pos hp.pos hr.pos
    have : e = 1 := by nlinarith
    subst this; simpa using h4

theorem OMA.solution : OMA.R_oeis_a295124_R1_H2_R1.H1 := by
  intro k hhi hodd hsf _
  obtain ⟨m, rfl⟩ := hodd
  have hm_hi : m ≤ 10 := by omega
  have not_sqf (d : ℕ) (hd : d * d ∣ 2 * m + 1) (hd1 : 1 < d) : False := by
    have := Nat.isUnit_iff.mp (hsf d hd)
    omega
  interval_cases m
  · refine ⟨3, by norm_num, by norm_num, fun d e hde => ?_⟩
    have hd1 : d = 1 := Nat.eq_one_of_mul_eq_one_right hde.symm
    subst hd1
    have he1 : e = 1 := by omega
    subst he1; norm_num
  · exact check_prime_k (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_prime_k (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_prime_k (q := 47) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact False.elim (not_sqf 3 (by decide) (by decide))
  · exact check_prime_k (q := 109) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_prime_k (q := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_pq_k (p := 3) (r := 5) (q := 4243) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  · exact check_prime_k (q := 223) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_prime_k (q := 59) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact check_pq_k (p := 3) (r := 7) (q := 1489) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
