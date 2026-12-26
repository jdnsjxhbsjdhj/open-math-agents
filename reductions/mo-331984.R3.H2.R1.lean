import OMAReductions.R_mo_331984_R3
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

-- Reduction mo-331984.R3.H2.R1 of step mo-331984.R3.H2
-- Credit: @albertpotter2300

namespace OMA.R_mo_331984_R3_H2_R1

private lemma div_prime_le_cototient {p x : ℕ} (hp : p.Prime) (hdvd : p ∣ x) (hx : x ≠ 0) :
    x / p ≤ x - x.totient := by
  have hk_pos : 0 < x.factorization p := Nat.Prime.factorization_pos_of_dvd hp hx hdvd
  set k := x.factorization p
  set m := x / p ^ k
  have hpk_dvd : p ^ k ∣ x := Nat.ordProj_dvd x p
  have hx_eq : x = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
  have hndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hx
  have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
  have htot : x.totient = p ^ (k - 1) * (p - 1) * m.totient := by
    rw [hx_eq, Nat.totient_mul hcop, Nat.totient_prime_pow hp hk_pos]
  have hm_le : m.totient ≤ m := Nat.totient_le m
  have hxp_eq : x / p = p ^ (k - 1) * m := by
    have : x = p * (p ^ (k - 1) * m) := by
      rw [hx_eq, ← mul_assoc, ← pow_succ']
      congr 2
      omega
    rw [this, Nat.mul_div_cancel_left _ hp.pos]
  have htot_le : x.totient + x / p ≤ x := by
    rw [htot, hxp_eq, hx_eq]
    have h1 : p ^ (k - 1) * (p - 1) * m.totient ≤ p ^ (k - 1) * (p - 1) * m :=
      Nat.mul_le_mul_left _ hm_le
    calc p ^ (k - 1) * (p - 1) * m.totient + p ^ (k - 1) * m
        ≤ p ^ (k - 1) * (p - 1) * m + p ^ (k - 1) * m := Nat.add_le_add_right h1 _
      _ = p ^ (k - 1) * ((p - 1) + 1) * m := by ring
      _ = p ^ (k - 1) * p * m := by rw [Nat.sub_add_cancel hp.pos]
      _ = p ^ k * m := by rw [← pow_succ, Nat.sub_add_cancel hk_pos]
  omega

/-- Automatic sharp bounds: for any `u > 1`, every solution `x - φ(x) = u` satisfies `u < x ≤ u^2`. -/
private lemma cototient_le_sq_of_gt_one {u x : ℕ} (hu : 1 < u) (hx : x - x.totient = u) :
    u < x ∧ x ≤ u ^ 2 := by
  have hx_ne0 : x ≠ 0 := by
    rintro rfl
    simp at hx
    omega
  have htot_pos : 0 < x.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hx_ne0)
  have htot_le : x.totient ≤ x := Nat.totient_le x
  have hux : u < x := by omega
  refine ⟨hux, ?_⟩
  have hx_ne1 : x ≠ 1 := by omega
  have hnot_prime : ¬ x.Prime := by
    intro hp
    have := Nat.totient_prime hp
    omega
  set p := x.minFac
  have hp : p.Prime := Nat.minFac_prime hx_ne1
  have hdvd : p ∣ x := Nat.minFac_dvd x
  have hp_sq : p ^ 2 ≤ x := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero hx_ne0) hnot_prime
  have hdiv_le_u : x / p ≤ u := by
    rw [← hx]
    exact div_prime_le_cototient hp hdvd hx_ne0
  have hx_eq : p * (x / p) = x := Nat.mul_div_cancel' hdvd
  have hp_le_div : p ≤ x / p := by
    have : p * p ≤ p * (x / p) := by
      rw [← sq, hx_eq]
      exact hp_sq
    exact Nat.le_of_mul_le_mul_left this hp.pos
  have hp_le_u : p ≤ u := le_trans hp_le_div hdiv_le_u
  calc x = p * (x / p) := hx_eq.symm
    _ ≤ u * u := Nat.mul_le_mul hp_le_u hdiv_le_u
    _ = u ^ 2 := (sq u).symm

/-- Unconditional witness for all prime powers `p^k` (`k ≥ 1`): `x = p^(k+1)`. -/
private lemma cototient_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    p ^ (k + 1) - (p ^ (k + 1)).totient = p ^ k := by
  have hk1 : 0 < k + 1 := by omega
  rw [Nat.totient_prime_pow hp hk1, Nat.add_sub_cancel]
  have hle : p ^ k * (p - 1) + p ^ k = p ^ (k + 1) := by
    calc p ^ k * (p - 1) + p ^ k
        = p ^ k * ((p - 1) + 1) := by ring
      _ = p ^ k * p := by rw [Nat.sub_add_cancel hp.pos]
      _ = p ^ (k + 1) := (pow_succ p k).symm
  omega

/-- Goldbach distinct-prime semiprime bridge: `x = p * q` gives cototient `p + q - 1`. -/
private lemma cototient_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p * q - (p * q).totient = p + q - 1 := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  have hp1 : 1 ≤ p := hp.one_le
  have hq1 : 1 ≤ q := hq.one_le
  zify [hp1, hq1, show (p - 1) * (q - 1) ≤ p * q from
    Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1),
    show 1 ≤ p + q by omega]
  ring

/-- Shifted-prime `3`-power family: `x = 3^(k+1) * q` gives cototient `3^k * (q + 2)`. -/
private lemma cototient_three_pow_mul_add_two {k q : ℕ} (hk : 1 ≤ k) (hq : q.Prime) (hne : q ≠ 3) :
    3 ^ (k + 1) * q - (3 ^ (k + 1) * q).totient = 3 ^ k * (q + 2) := by
  have h3 : Nat.Prime 3 := by decide
  have hcop : Nat.Coprime (3 ^ (k + 1)) q :=
    ((Nat.coprime_primes h3 hq).mpr hne.symm).pow_left (k + 1)
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow h3 (by omega), Nat.add_sub_cancel,
      Nat.totient_prime hq]
  have hq1 : 1 ≤ q := hq.one_le
  have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := pow_succ 3 k
  have hle : 3 ^ k * (3 - 1) * (q - 1) ≤ 3 ^ (k + 1) * q := by
    rw [hpow]
    calc 3 ^ k * (3 - 1) * (q - 1)
        = 3 ^ k * (2 * (q - 1)) := by ring
      _ ≤ 3 ^ k * (3 * q) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 ^ k * 3 * q := by ring
  rw [hpow] at hle ⊢
  zify [hq1, hle]
  ring

/-- Remaining odd multiples of `3` above `32773` not covered by prime powers, Goldbach semiprimes,
`p + 2`, or the `3^k * (q + 2)` family. -/
def H1 : Prop :=
  ∀ u : ℕ, 32773 < u → u % 2 = 1 → 3 ∣ u →
    (∀ p : ℕ, p.Prime → 5 ≤ p → u ≠ p + 2) →
    (∀ p k : ℕ, p.Prime → 1 ≤ k → u ≠ p ^ k) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → u ≠ p + q - 1) →
    (∀ k q : ℕ, 1 ≤ k → q.Prime → q ≠ 3 → u ≠ 3 ^ k * (q + 2)) →
    ∃ x : ℕ, x - x.totient = u

/-- Remaining odd `u ≡ 1 (mod 4)` above `32773` coprime to `3`, not covered by prime powers,
Goldbach semiprimes, or `p + 2`. -/
def H2 : Prop :=
  ∀ u : ℕ, 32773 < u → u % 2 = 1 → ¬ 3 ∣ u → u % 4 = 1 →
    (∀ p : ℕ, p.Prime → 5 ≤ p → u ≠ p + 2) →
    (∀ p k : ℕ, p.Prime → 1 ≤ k → u ≠ p ^ k) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → u ≠ p + q - 1) →
    ∃ x : ℕ, x - x.totient = u

/-- Remaining odd `u ≡ 3 (mod 4)` above `32773` coprime to `3`, not covered by prime powers,
Goldbach semiprimes, or `p + 2`. -/
def H3 : Prop :=
  ∀ u : ℕ, 32773 < u → u % 2 = 1 → ¬ 3 ∣ u → u % 4 = 3 →
    (∀ p : ℕ, p.Prime → 5 ≤ p → u ≠ p + 2) →
    (∀ p k : ℕ, p.Prime → 1 ≤ k → u ≠ p ^ k) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → u ≠ p + q - 1) →
    ∃ x : ℕ, x - x.totient = u

/-- If `p` is prime and `p ∣ x` with `x ≠ 0`, then `x / p ≤ x - x.totient`. -/

theorem main : H1 → H2 → H3 → OMA.R_mo_331984_R3.H2 := by
  intro h1 h2 h3 u hu hodd hnot_p2
  have hex : ∃ x : ℕ, x - x.totient = u := by
    by_cases hpp : ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ u = p ^ k
    · rcases hpp with ⟨p, k, hp, hk, rfl⟩
      exact ⟨p ^ (k + 1), cototient_prime_pow hp hk⟩
    · push Not at hpp
      by_cases hgb : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ u = p + q - 1
      · rcases hgb with ⟨p, q, hp, hq, hne, rfl⟩
        exact ⟨p * q, cototient_semiprime hp hq hne⟩
      · push Not at hgb
        by_cases h3dvd : 3 ∣ u
        · by_cases h3p2 : ∃ k q : ℕ, 1 ≤ k ∧ q.Prime ∧ q ≠ 3 ∧ u = 3 ^ k * (q + 2)
          · rcases h3p2 with ⟨k, q, hk, hq, hne, rfl⟩
            exact ⟨3 ^ (k + 1) * q, cototient_three_pow_mul_add_two hk hq hne⟩
          · push Not at h3p2
            exact h1 u hu hodd h3dvd hnot_p2 hpp hgb h3p2
        · have hmod4 : u % 4 = 1 ∨ u % 4 = 3 := by omega
          rcases hmod4 with hm1 | hm3
          · exact h2 u hu hodd h3dvd hm1 hnot_p2 hpp hgb
          · exact h3 u hu hodd h3dvd hm3 hnot_p2 hpp hgb
  rcases hex with ⟨x, hx⟩
  have hb := cototient_le_sq_of_gt_one (by omega : 1 < u) hx
  exact ⟨x, hb.1, hb.2, hx⟩

end OMA.R_mo_331984_R3_H2_R1
